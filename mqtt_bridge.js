/* =====================================================================
 * ماژول ارتباط اینترنتی MQTT روی WebSocket + رمزنگاری AES-128-CBC و HMAC-SHA256
 * بدون نیاز به هیچ کتابخانه خارجی یا اینترنت CDN (سازگار با HTTP / HTTPS / فایل)
 * ===================================================================== */
(function (global) {
  'use strict';

  const SBOX = new Uint8Array([
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16
  ]);
  const INV_SBOX = new Uint8Array(256);
  for (let i = 0; i < 256; i++) INV_SBOX[SBOX[i]] = i;
  const RCON = [0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,0x1b,0x36];

  function gmul(a, b) {
    let p = 0;
    for (let i = 0; i < 8; i++) {
      if (b & 1) p ^= a;
      const hi = a & 0x80;
      a = (a << 1) & 0xff;
      if (hi) a ^= 0x1b;
      b >>>= 1;
    }
    return p;
  }

  function expandKey128(key16) {
    const w = new Uint8Array(176);
    w.set(key16, 0);
    for (let i = 4; i < 44; i++) {
      const prev = (i - 1) * 4;
      let t0 = w[prev], t1 = w[prev + 1], t2 = w[prev + 2], t3 = w[prev + 3];
      if (i % 4 === 0) {
        const tmp = t0;
        t0 = SBOX[t1] ^ RCON[(i / 4) - 1];
        t1 = SBOX[t2];
        t2 = SBOX[t3];
        t3 = SBOX[tmp];
      }
      const p4 = (i - 4) * 4, cur = i * 4;
      w[cur]     = w[p4]     ^ t0;
      w[cur + 1] = w[p4 + 1] ^ t1;
      w[cur + 2] = w[p4 + 2] ^ t2;
      w[cur + 3] = w[p4 + 3] ^ t3;
    }
    return w;
  }

  function addRoundKey(s, rk, off) {
    for (let i = 0; i < 16; i++) s[i] ^= rk[off + i];
  }

  function aesEncryptBlock(block, rk) {
    const s = new Uint8Array(block);
    addRoundKey(s, rk, 0);
    for (let r = 1; r <= 10; r++) {
      for (let i = 0; i < 16; i++) s[i] = SBOX[s[i]];
      let t = s[1]; s[1] = s[5]; s[5] = s[9]; s[9] = s[13]; s[13] = t;
      t = s[2]; s[2] = s[10]; s[10] = t; t = s[6]; s[6] = s[14]; s[14] = t;
      t = s[15]; s[15] = s[11]; s[11] = s[7]; s[7] = s[3]; s[3] = t;
      if (r < 10) {
        for (let c = 0; c < 4; c++) {
          const i = c * 4;
          const a0 = s[i], a1 = s[i + 1], a2 = s[i + 2], a3 = s[i + 3];
          s[i]     = gmul(a0, 2) ^ gmul(a1, 3) ^ a2 ^ a3;
          s[i + 1] = a0 ^ gmul(a1, 2) ^ gmul(a2, 3) ^ a3;
          s[i + 2] = a0 ^ a1 ^ gmul(a2, 2) ^ gmul(a3, 3);
          s[i + 3] = gmul(a0, 3) ^ a1 ^ a2 ^ gmul(a3, 2);
        }
      }
      addRoundKey(s, rk, r * 16);
    }
    return s;
  }

  function aesDecryptBlock(block, rk) {
    const s = new Uint8Array(block);
    addRoundKey(s, rk, 160);
    for (let r = 9; r >= 0; r--) {
      let t = s[13]; s[13] = s[9]; s[9] = s[5]; s[5] = s[1]; s[1] = t;
      t = s[2]; s[2] = s[10]; s[10] = t; t = s[6]; s[6] = s[14]; s[14] = t;
      t = s[3]; s[3] = s[7]; s[7] = s[11]; s[11] = s[15]; s[15] = t;
      for (let i = 0; i < 16; i++) s[i] = INV_SBOX[s[i]];
      addRoundKey(s, rk, r * 16);
      if (r > 0) {
        for (let c = 0; c < 4; c++) {
          const i = c * 4;
          const a0 = s[i], a1 = s[i + 1], a2 = s[i + 2], a3 = s[i + 3];
          s[i]     = gmul(a0, 14) ^ gmul(a1, 11) ^ gmul(a2, 13) ^ gmul(a3, 9);
          s[i + 1] = gmul(a0, 9)  ^ gmul(a1, 14) ^ gmul(a2, 11) ^ gmul(a3, 13);
          s[i + 2] = gmul(a0, 13) ^ gmul(a1, 9)  ^ gmul(a2, 14) ^ gmul(a3, 11);
          s[i + 3] = gmul(a0, 11) ^ gmul(a1, 13) ^ gmul(a2, 9)  ^ gmul(a3, 14);
        }
      }
    }
    return s;
  }

  const SHA_K = new Uint32Array([
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
  ]);

  function rotr(x, n) { return (x >>> n) | (x << (32 - n)); }

  function sha256(bytes) {
    const H = new Uint32Array([
      0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
      0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
    ]);
    const bitLen = bytes.length * 8;
    const padLen = ((bytes.length + 9 + 63) & ~63);
    const buf = new Uint8Array(padLen);
    buf.set(bytes, 0);
    buf[bytes.length] = 0x80;
    const dv = new DataView(buf.buffer);
    dv.setUint32(padLen - 8, Math.floor(bitLen / 0x100000000), false);
    dv.setUint32(padLen - 4, bitLen >>> 0, false);

    const w = new Uint32Array(64);
    for (let off = 0; off < padLen; off += 64) {
      for (let i = 0; i < 16; i++) w[i] = dv.getUint32(off + i * 4, false);
      for (let i = 16; i < 64; i++) {
        const s0 = rotr(w[i - 15], 7) ^ rotr(w[i - 15], 18) ^ (w[i - 15] >>> 3);
        const s1 = rotr(w[i - 2], 17) ^ rotr(w[i - 2], 19) ^ (w[i - 2] >>> 10);
        w[i] = (w[i - 16] + s0 + w[i - 7] + s1) >>> 0;
      }
      let a = H[0], b = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
      for (let i = 0; i < 64; i++) {
        const S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
        const ch = (e & f) ^ ((~e) & g);
        const t1 = (h + S1 + ch + SHA_K[i] + w[i]) >>> 0;
        const S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
        const maj = (a & b) ^ (a & c) ^ (b & c);
        const t2 = (S0 + maj) >>> 0;
        h = g; g = f; f = e; e = (d + t1) >>> 0;
        d = c; c = b; b = a; a = (t1 + t2) >>> 0;
      }
      H[0] = (H[0] + a) >>> 0; H[1] = (H[1] + b) >>> 0;
      H[2] = (H[2] + c) >>> 0; H[3] = (H[3] + d) >>> 0;
      H[4] = (H[4] + e) >>> 0; H[5] = (H[5] + f) >>> 0;
      H[6] = (H[6] + g) >>> 0; H[7] = (H[7] + h) >>> 0;
    }
    const out = new Uint8Array(32);
    const odv = new DataView(out.buffer);
    for (let i = 0; i < 8; i++) odv.setUint32(i * 4, H[i], false);
    return out;
  }

  function hmacSha256(keyBytes, msgBytes) {
    const k = new Uint8Array(64);
    k.set(keyBytes.length > 64 ? sha256(keyBytes) : keyBytes, 0);
    const inner = new Uint8Array(64 + msgBytes.length);
    const outer = new Uint8Array(64 + 32);
    for (let i = 0; i < 64; i++) {
      inner[i] = k[i] ^ 0x36;
      outer[i] = k[i] ^ 0x5c;
    }
    inner.set(msgBytes, 64);
    outer.set(sha256(inner), 64);
    return sha256(outer);
  }

  function hexToBytes16(hex32) {
    if (!hex32 || !/^[0-9a-fA-F]{32}$/.test(hex32)) return null;
    const out = new Uint8Array(16);
    for (let i = 0; i < 16; i++) out[i] = parseInt(hex32.substr(i * 2, 2), 16);
    return out;
  }

  function randBytes(n) {
    const out = new Uint8Array(n);
    if (global.crypto && global.crypto.getRandomValues) {
      global.crypto.getRandomValues(out);
    } else {
      for (let i = 0; i < n; i++) out[i] = Math.floor(Math.random() * 256);
    }
    return out;
  }

  function bytesToB64(bytes) {
    let bin = '';
    for (let i = 0; i < bytes.length; i++) bin += String.fromCharCode(bytes[i]);
    return btoa(bin);
  }

  function b64ToBytes(str) {
    const bin = atob(String(str).trim());
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  const txtEnc = new TextEncoder();
  const txtDec = new TextDecoder('utf-8');

  function encryptJson(keyHex, obj) {
    const encKey = hexToBytes16(keyHex);
    if (!encKey) throw new Error('Invalid AES key');
    const macKey = sha256(encKey);
    const rk = expandKey128(encKey);

    const raw = txtEnc.encode(JSON.stringify(obj));
    const pad = 16 - (raw.length % 16);
    const padded = new Uint8Array(raw.length + pad);
    padded.set(raw, 0);
    padded.fill(pad, raw.length);

    const iv = randBytes(16);
    const out = new Uint8Array(16 + padded.length + 16);
    out.set(iv, 0);

    let prev = iv;
    for (let off = 0; off < padded.length; off += 16) {
      const blk = new Uint8Array(16);
      for (let j = 0; j < 16; j++) blk[j] = padded[off + j] ^ prev[j];
      const ct = aesEncryptBlock(blk, rk);
      out.set(ct, 16 + off);
      prev = ct;
    }

    const mac = hmacSha256(macKey, out.subarray(0, 16 + padded.length));
    out.set(mac.subarray(0, 16), 16 + padded.length);
    return bytesToB64(out);
  }

  function decryptJson(keyHex, b64Str) {
    const encKey = hexToBytes16(keyHex);
    if (!encKey) return null;
    const bin = b64ToBytes(b64Str);
    if (bin.length < 48 || ((bin.length - 32) % 16) !== 0) return null;

    const macKey = sha256(encKey);
    const ctLen = bin.length - 32;
    const calc = hmacSha256(macKey, bin.subarray(0, 16 + ctLen));
    let diff = 0;
    for (let i = 0; i < 16; i++) diff |= (calc[i] ^ bin[16 + ctLen + i]);
    if (diff !== 0) return null;

    const rk = expandKey128(encKey);
    const plain = new Uint8Array(ctLen);
    let prev = bin.subarray(0, 16);
    for (let off = 0; off < ctLen; off += 16) {
      const ctBlk = bin.subarray(16 + off, 32 + off);
      const dec = aesDecryptBlock(ctBlk, rk);
      for (let j = 0; j < 16; j++) plain[off + j] = dec[j] ^ prev[j];
      prev = ctBlk;
    }

    const pad = plain[ctLen - 1];
    if (pad === 0 || pad > 16 || pad > ctLen) return null;
    for (let i = ctLen - pad; i < ctLen; i++) {
      if (plain[i] !== pad) return null;
    }
    return JSON.parse(txtDec.decode(plain.subarray(0, ctLen - pad)));
  }

  // MQTT 3.1.1 over WebSocket
  function encodeRemLen(len) {
    const out = [];
    do {
      let b = len % 128;
      len = Math.floor(len / 128);
      if (len > 0) b |= 0x80;
      out.push(b);
    } while (len > 0);
    return out;
  }

  function pushStr(arr, str) {
    const b = txtEnc.encode(str || '');
    arr.push((b.length >> 8) & 0xff, b.length & 0xff);
    for (let i = 0; i < b.length; i++) arr.push(b[i]);
  }

  function buildConnectPkt(cid, user, pass, keepAliveSec) {
    const body = [0x00, 0x04, 0x4d, 0x51, 0x54, 0x54, 0x04];
    let flags = 0x02;
    if (user) flags |= 0x80;
    if (user && pass) flags |= 0x40;
    body.push(flags, (keepAliveSec >> 8) & 0xff, keepAliveSec & 0xff);
    pushStr(body, cid);
    if (user) pushStr(body, user);
    if (user && pass) pushStr(body, pass);
    return new Uint8Array([0x10, ...encodeRemLen(body.length), ...body]);
  }

  function buildSubscribePkt(pktId, topic) {
    const body = [(pktId >> 8) & 0xff, pktId & 0xff];
    pushStr(body, topic);
    body.push(0x00);
    return new Uint8Array([0x82, ...encodeRemLen(body.length), ...body]);
  }

  function buildPublishPkt(topic, payloadStr) {
    const body = [];
    pushStr(body, topic);
    const p = txtEnc.encode(payloadStr);
    const pkt = new Uint8Array(1 + 4 + body.length + p.length);
    const rem = encodeRemLen(body.length + p.length);
    let pos = 0;
    pkt[pos++] = 0x30;
    for (let i = 0; i < rem.length; i++) pkt[pos++] = rem[i];
    pkt.set(body, pos); pos += body.length;
    pkt.set(p, pos);
    return pkt.subarray(0, pos + p.length);
  }

  class MqttWsClient {
    constructor() {
      this.ws = null;
      this.connected = false;
      this.cfg = null;
      this.pktId = 1;
      this.pingTimer = null;
      this.rxChunks = new Uint8Array(0);
      this.onOpen = null;
      this.onClose = null;
      this.onMessage = null;
    }

    _baseTopic() {
      const raw = (this.cfg && this.cfg.topicPrefix) ? String(this.cfg.topicPrefix).trim() : '';
      const pfx = raw.replace(/^\/+|\/+$/g, '') || 'mh';
      return `${pfx}/${this.cfg.deviceId}`;
    }

    connect(cfg) {
      this.close();
      this.cfg = Object.assign({}, cfg);
      const url = (cfg.wsUrl || '').trim() ||
        ((global.location && global.location.protocol === 'https:')
          ? 'wss://broker.emqx.io:8084/mqtt'
          : 'ws://broker.emqx.io:8083/mqtt');
      try {
        this.ws = new WebSocket(url, 'mqtt');
      } catch (e) {
        if (this.onClose) this.onClose('ws_init_fail');
        return;
      }
      this.ws.binaryType = 'arraybuffer';
      this.ws.onopen = () => {
        const wcid = (cfg.webClientId || '').trim();
        const cid = wcid || ('pwa_' + Math.random().toString(16).slice(2, 10));
        this.ws.send(buildConnectPkt(cid, cfg.username || '', cfg.password || '', 40));
      };
      this.ws.onmessage = (ev) => {
        const chunk = new Uint8Array(ev.data);
        const merged = new Uint8Array(this.rxChunks.length + chunk.length);
        merged.set(this.rxChunks, 0);
        merged.set(chunk, this.rxChunks.length);
        this.rxChunks = merged;
        this._drainFrames();
      };
      this.ws.onerror = () => {};
      this.ws.onclose = () => {
        const was = this.connected;
        this.connected = false;
        if (this.pingTimer) { clearInterval(this.pingTimer); this.pingTimer = null; }
        if (this.onClose) this.onClose(was ? 'closed' : 'failed');
      };
    }

    _drainFrames() {
      while (this.rxChunks.length >= 2) {
        const hdr = this.rxChunks[0];
        let mult = 1, len = 0, idx = 1, done = false;
        while (idx < this.rxChunks.length) {
          const b = this.rxChunks[idx++];
          len += (b & 0x7f) * mult;
          if ((b & 0x80) === 0) { done = true; break; }
          mult *= 128;
          if (idx > 5) { this.close(); return; }
        }
        if (!done || this.rxChunks.length < idx + len) break;
        const body = this.rxChunks.subarray(idx, idx + len);
        this.rxChunks = this.rxChunks.subarray(idx + len);
        this._handleFrame(hdr, body);
      }
    }

    _handleFrame(hdr, body) {
      const t = hdr & 0xf0;
      if (t === 0x20 && body.length >= 2) {
        if (body[1] === 0) {
          this.connected = true;
          this.ws.send(buildSubscribePkt(this.pktId++, `${this._baseTopic()}/#`));
          if (this.pingTimer) clearInterval(this.pingTimer);
          this.pingTimer = setInterval(() => {
            if (this.ws && this.ws.readyState === 1) this.ws.send(new Uint8Array([0xc0, 0x00]));
          }, 25000);
          if (this.onOpen) this.onOpen();
        } else {
          const rc = body[1];
          this.close();
          if (this.onClose) this.onClose('connack_' + rc);
        }
      } else if (t === 0x30 && body.length >= 2) {
        const tLen = (body[0] << 8) | body[1];
        let pos = 2 + tLen;
        if (pos > body.length) return;
        const topic = txtDec.decode(body.subarray(2, 2 + tLen));
        const qos = (hdr >> 1) & 0x03;
        if (qos > 0) pos += 2;
        if (pos > body.length) return;
        const payStr = txtDec.decode(body.subarray(pos));
        const retained = (hdr & 0x01) === 1;
        try {
          const obj = decryptJson(this.cfg.aesKeyHex, payStr);
          if (obj && this.onMessage) this.onMessage(topic, obj, retained);
        } catch {}
      }
    }

    publish(subTopic, obj) {
      if (!this.connected || !this.ws || this.ws.readyState !== 1 || !this.cfg) return false;
      const b64 = encryptJson(this.cfg.aesKeyHex, obj);
      this.ws.send(buildPublishPkt(`${this._baseTopic()}/${subTopic}`, b64));
      return true;
    }

    close() {
      this.connected = false;
      this.rxChunks = new Uint8Array(0);
      if (this.pingTimer) { clearInterval(this.pingTimer); this.pingTimer = null; }
      if (this.ws) {
        try { this.ws.onclose = null; this.ws.close(); } catch {}
        this.ws = null;
      }
    }
  }

  // ===================================================================
  // ۴. مولد آفلاین QR Code (Byte Mode, ECC-L, Version 1..15, خروجی SVG)
  // ===================================================================
  const QR_VERS_L = [
    null,
    [19, 7, 1, 0], [34, 10, 1, 0], [55, 15, 1, 0], [80, 20, 1, 0],
    [108, 26, 1, 0], [136, 18, 2, 0], [156, 20, 2, 0], [194, 24, 2, 0],
    [232, 30, 2, 0], [274, 18, 2, 2], [324, 20, 4, 0], [370, 24, 2, 2],
    [428, 26, 4, 0], [461, 30, 3, 1], [523, 22, 5, 1]
  ];
  const QR_ALIGN_POS = [
    [], [], [6, 18], [6, 22], [6, 26], [6, 30], [6, 34],
    [6, 22, 38], [6, 24, 42], [6, 26, 46], [6, 28, 50],
    [6, 30, 54], [6, 32, 58], [6, 34, 62], [6, 26, 46, 66], [6, 26, 48, 70]
  ];
  const QR_EXP = new Uint8Array(512);
  const QR_LOG = new Uint8Array(256);
  {
    let x = 1;
    for (let i = 0; i < 255; i++) {
      QR_EXP[i] = x;
      QR_EXP[i + 255] = x;
      QR_LOG[x] = i;
      x = (x << 1) ^ ((x & 0x80) ? 0x11d : 0);
    }
  }
  function gfMul(a, b) {
    return (a === 0 || b === 0) ? 0 : QR_EXP[QR_LOG[a] + QR_LOG[b]];
  }
  function rsPoly(deg) {
    let p = [1];
    for (let i = 0; i < deg; i++) {
      const next = new Array(p.length + 1).fill(0);
      for (let j = 0; j < p.length; j++) {
        next[j] ^= p[j];
        next[j + 1] ^= gfMul(p[j], QR_EXP[i]);
      }
      p = next;
    }
    return p;
  }
  function rsCompute(data, ecLen) {
    const gen = rsPoly(ecLen);
    const buf = new Uint8Array(data.length + ecLen);
    buf.set(data, 0);
    for (let i = 0; i < data.length; i++) {
      const coef = buf[i];
      if (coef !== 0) {
        for (let j = 0; j < gen.length; j++) {
          buf[i + j] ^= gfMul(gen[j], coef);
        }
      }
    }
    return buf.subarray(data.length);
  }
  function encodeQrData(bytes) {
    let ver = 0;
    for (let v = 1; v < QR_VERS_L.length; v++) {
      const hdrBytes = v < 10 ? 2 : 3;
      const cap = QR_VERS_L[v][0] - hdrBytes;
      if (bytes.length <= cap) { ver = v; break; }
    }
    if (!ver) return null;
    const [totalDc, ecPerBlk, g1, g2] = QR_VERS_L[ver];
    const totalBlks = g1 + g2;
    const baseLen = Math.floor(totalDc / totalBlks);
    const remLen = totalDc % totalBlks;
    const g1Actual = remLen ? (totalBlks - remLen) : totalBlks;

    const bits = [];
    const pushBits = (val, n) => { for (let i = n - 1; i >= 0; i--) bits.push((val >>> i) & 1); };
    pushBits(4, 4); // Byte mode
    pushBits(bytes.length, ver < 10 ? 8 : 16);
    for (let i = 0; i < bytes.length; i++) pushBits(bytes[i], 8);
    const maxBits = totalDc * 8;
    const term = Math.min(4, maxBits - bits.length);
    for (let i = 0; i < term; i++) bits.push(0);
    while (bits.length % 8 !== 0) bits.push(0);
    let padIdx = 0;
    while (bits.length < maxBits) {
      pushBits(padIdx & 1 ? 0x11 : 0xec, 8);
      padIdx++;
    }
    const dc = new Uint8Array(totalDc);
    for (let i = 0; i < totalDc; i++) {
      let v = 0;
      for (let b = 0; b < 8; b++) v = (v << 1) | bits[i * 8 + b];
      dc[i] = v;
    }

    const blocks = [], ecBlocks = [];
    let pos = 0, maxD = 0;
    for (let b = 0; b < totalBlks; b++) {
      const len = baseLen + (b >= g1Actual ? 1 : 0);
      const sub = dc.subarray(pos, pos + len);
      pos += len;
      blocks.push(sub);
      ecBlocks.push(rsCompute(sub, ecPerBlk));
      if (len > maxD) maxD = len;
    }
    const codewords = [];
    for (let i = 0; i < maxD; i++) {
      for (let b = 0; b < totalBlks; b++) if (i < blocks[b].length) codewords.push(blocks[b][i]);
    }
    for (let i = 0; i < ecPerBlk; i++) {
      for (let b = 0; b < totalBlks; b++) codewords.push(ecBlocks[b][i]);
    }
    return { ver, codewords };
  }
  function bchFormatBits(maskIdx) {
    // ECC L = 01 -> data = (1 << 3) | maskIdx
    let d = (1 << 3) | maskIdx;
    let r = d << 10;
    while (31 - Math.clz32(r) >= 10) r ^= 0x537 << (31 - Math.clz32(r) - 10);
    return ((d << 10) | r) ^ 0x5412;
  }
  function bchVersionBits(ver) {
    let r = ver << 12;
    while (31 - Math.clz32(r) >= 12) r ^= 0x1f25 << (31 - Math.clz32(r) - 12);
    return (ver << 12) | r;
  }
  function buildQrMatrix(text) {
    const bytes = txtEnc.encode(text || '');
    const enc = encodeQrData(bytes);
    if (!enc) return null;
    const { ver, codewords } = enc;
    const sz = ver * 4 + 17;
    const mat = Array.from({ length: sz }, () => new Int8Array(sz)); // 0=free, 1=white_fixed, 2=black_fixed
    const setFixed = (r, c, blk) => { if (r >= 0 && r < sz && c >= 0 && c < sz) mat[r][c] = blk ? 2 : 1; };
    const placeFinder = (tr, tc) => {
      for (let dr = -1; dr <= 7; dr++) {
        for (let dc = -1; dc <= 7; dc++) {
          const blk = (dr >= 0 && dr <= 6 && dc >= 0 && dc <= 6) &&
            (dr === 0 || dr === 6 || dc === 0 || dc === 6 || (dr >= 2 && dr <= 4 && dc >= 2 && dc <= 4));
          setFixed(tr + dr, tc + dc, blk);
        }
      }
    };
    placeFinder(0, 0);
    placeFinder(0, sz - 7);
    placeFinder(sz - 7, 0);
    for (let i = 8; i < sz - 8; i++) {
      setFixed(6, i, i % 2 === 0);
      setFixed(i, 6, i % 2 === 0);
    }
    const al = QR_ALIGN_POS[ver];
    for (let i = 0; i < al.length; i++) {
      for (let j = 0; j < al.length; j++) {
        const r = al[i], c = al[j];
        if ((r < 9 && c < 9) || (r < 9 && c >= sz - 9) || (r >= sz - 9 && c < 9)) continue;
        for (let dr = -2; dr <= 2; dr++) {
          for (let dc = -2; dc <= 2; dc++) {
            setFixed(r + dr, c + dc, Math.abs(dr) === 2 || Math.abs(dc) === 2 || (dr === 0 && dc === 0));
          }
        }
      }
    }
    // رزرو فرمت و نسخه + Dark Module
    setFixed(sz - 8, 8, true);
    for (let i = 0; i < 9; i++) {
      if (i !== 6) { setFixed(8, i, false); setFixed(i, 8, false); }
    }
    for (let i = 0; i < 8; i++) { setFixed(8, sz - 1 - i, false); setFixed(sz - 1 - i, 8, false); }
    if (ver >= 7) {
      const vb = bchVersionBits(ver);
      for (let i = 0; i < 18; i++) {
        const b = (vb >>> i) & 1;
        setFixed(Math.floor(i / 3), sz - 11 + (i % 3), b);
        setFixed(sz - 11 + (i % 3), Math.floor(i / 3), b);
      }
    }

    // چیدمان زیگزاگی داده‌ها و ارزیابی بهترین ماسک از ۰ تا ۷
    const coords = [];
    let dir = -1, col = sz - 1;
    while (col > 0) {
      if (col === 6) col--;
      for (let k = 0; k < sz; k++) {
        const r = dir < 0 ? (sz - 1 - k) : k;
        if (mat[r][col] === 0) coords.push([r, col]);
        if (mat[r][col - 1] === 0) coords.push([r, col - 1]);
      }
      col -= 2; dir = -dir;
    }

    const totalBits = [];
    for (let i = 0; i < codewords.length; i++) {
      for (let b = 7; b >= 0; b--) totalBits.push((codewords[i] >>> b) & 1);
    }

    let bestGrid = null, bestPen = 1e9;
    for (let mask = 0; mask < 8; mask++) {
      const g = mat.map(row => Array.from(row, v => v === 2 ? 1 : 0));
      for (let idx = 0; idx < coords.length; idx++) {
        const [r, c] = coords[idx];
        const bit = idx < totalBits.length ? totalBits[idx] : 0;
        let m = false;
        if (mask === 0) m = ((r + c) % 2) === 0;
        else if (mask === 1) m = (r % 2) === 0;
        else if (mask === 2) m = (c % 3) === 0;
        else if (mask === 3) m = ((r + c) % 3) === 0;
        else if (mask === 4) m = ((Math.floor(r / 2) + Math.floor(c / 3)) % 2) === 0;
        else if (mask === 5) m = (((r * c) % 2) + ((r * c) % 3)) === 0;
        else if (mask === 6) m = ((((r * c) % 2) + ((r * c) % 3)) % 2) === 0;
        else m = ((((r + c) % 2) + ((r * c) % 3)) % 2) === 0;
        g[r][c] = bit ^ (m ? 1 : 0);
      }
      const fb = bchFormatBits(mask);
      for (let i = 0; i < 6; i++) g[8][i] = (fb >>> (14 - i)) & 1;
      g[8][7] = (fb >>> 8) & 1;
      g[8][8] = (fb >>> 7) & 1;
      g[7][8] = (fb >>> 6) & 1;
      for (let i = 0; i < 6; i++) g[5 - i][8] = (fb >>> (5 - i)) & 1;
      for (let i = 0; i < 8; i++) g[8][sz - 1 - i] = (fb >>> i) & 1;
      for (let i = 0; i < 7; i++) g[sz - 1 - i][8] = (fb >>> (14 - i)) & 1;

      let pen = 0;
      for (let r = 0; r < sz; r++) {
        let run = 1;
        for (let c = 1; c < sz; c++) {
          if (g[r][c] === g[r][c - 1]) { if (++run === 5) pen += 3; else if (run > 5) pen++; }
          else run = 1;
        }
      }
      for (let c = 0; c < sz; c++) {
        let run = 1;
        for (let r = 1; r < sz; r++) {
          if (g[r][c] === g[r - 1][c]) { if (++run === 5) pen += 3; else if (run > 5) pen++; }
          else run = 1;
        }
      }
      for (let r = 0; r < sz - 1; r++) {
        for (let c = 0; c < sz - 1; c++) {
          const s = g[r][c] + g[r][c + 1] + g[r + 1][c] + g[r + 1][c + 1];
          if (s === 0 || s === 4) pen += 3;
        }
      }
      if (pen < bestPen) { bestPen = pen; bestGrid = g; }
    }
    return { size: sz, grid: bestGrid };
  }

  function makeQrSvg(text, sizePx = 180) {
    const q = buildQrMatrix(text);
    if (!q) return '';
    const quiet = 2, dim = q.size + quiet * 2;
    let paths = '';
    for (let r = 0; r < q.size; r++) {
      let c = 0;
      while (c < q.size) {
        if (q.grid[r][c]) {
          let w = 1;
          while (c + w < q.size && q.grid[r][c + w]) w++;
          paths += `M${c + quiet} ${r + quiet}h${w}v1h-${w}z`;
          c += w;
        } else c++;
      }
    }
    return `<svg xmlns="http://www.w3.org/2000/svg" width="${sizePx}" height="${sizePx}" viewBox="0 0 ${dim} ${dim}" shape-rendering="crispEdges"><rect width="${dim}" height="${dim}" fill="#fff"/><path d="${paths}" fill="#000"/></svg>`;
  }

  global.MqttCryptoBridge = {
    encryptJson,
    decryptJson,
    sha256,
    hmacSha256,
    MqttWsClient,
    makeQrSvg,
    _encodeQrData: encodeQrData
  };
})(typeof window !== 'undefined' ? window : globalThis);
