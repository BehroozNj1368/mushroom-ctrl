'use strict';

// =====================================================================
// کلاینت آفلاین سامانه هوشمند پرورش قارچ (۱۰۰٪ فارسی و بدون کتابخانه خارجی)
// =====================================================================

const FA_DIGITS = ['۰', '۱', '۲', '۳', '۴', '۵', '۶', '۷', '۸', '۹'];
function lsGet(k, defVal = '') { try { return localStorage.getItem(k) ?? defVal; } catch { return defVal; } }
function lsSet(k, v) { try { localStorage.setItem(k, v); } catch {} }
function lsDel(k) { try { localStorage.removeItem(k); } catch {} }
function ssGet(k, defVal = '') { try { return sessionStorage.getItem(k) ?? defVal; } catch { return defVal; } }
function ssSet(k, v) { try { sessionStorage.setItem(k, v); } catch {} }
function ssDel(k) { try { sessionStorage.removeItem(k); } catch {} }

let authToken = lsGet('mh_token', '');
let authRequired = false;
let latestStatus = null;
let selectedStatsDays = 1;
let openAccordions = new Set();
let pollTimer = null;
let autoSyncAttempted = false;
let currentTab = 0;
let activeCycleDetailId = '';
let activeCycleSubTab = 'stats';
let activeCycleDetailCache = null;
let chartFilterState = { tMax: true, tMin: true, bedMax: true, bedMin: true, hMax: true, hMin: true };
let _twoStepDelState = null;
let pollFailCount = 0;
let statusInFlight = false;
let evLogCatFilter = -1;
let evLogChFilter = -1;
let evLogFrom = '';
let evLogTo = '';
let evLogTick = 0;

// وضعیت ارتباط دوگانه (مستقیم روی وای‌فای محلی یا از راه دور با MQTT رمزگذاری‌شده)
let appConnPref = lsGet('mh_conn_pref', 'auto'); // 'auto' | 'direct' | 'mqtt'
let connMode = 'direct'; // 'direct' | 'mqtt'
let isConnectedNow = false;
let mqttWaitTimedOut = false;
let _memMqttProf = null;
let mqttClient = null;
let mqttBootId = 0;
let mqttServerCsq = 0;
let mqttSeq = 0;
let mqttLastStateAt = 0;
let mqttReconnectTimer = null;
let _offlineRetryTimer = null;
let _mqttStateWaitTimer = null;
let _directUpgradeBusy = false;
let mqttCachedCfg = { ac: null, aux: null, progs: [] };
let mqttCachedStats = {};
let mqttPin = ssGet('mh_mqtt_pin', '');
let mqttPinVerified = false;
let mqttDevLoadedOnce = false;
let mqttWifiBank = [];
const mqttPendingAcks = new Map();
const mqttRpcChunks = new Map();

const DEFAULT_MQTT_HOST = 'mqtt.mqttcloud.ir';
const DEFAULT_MQTT_PORT = 1883;
const DEFAULT_MQTT_WS_URL = 'wss://mqtt.mqttcloud.ir/mqtt';
const DEFAULT_PWA_BASE_URL = 'https://behrooznj1368.github.io/mushroom-ctrl/';
let _mqttCloseReason = '';

function normalizeTopicPrefixJs(raw) {
  return String(raw || '').trim().replace(/^\/+|\/+$/g, '').replace(/[^A-Za-z0-9_/-]/g, '');
}

function isFileOrRemoteHost() {
  const proto = (window.location && window.location.protocol) || '';
  if (proto === 'file:' || proto === 'content:') return true;
  const host = ((window.location && window.location.hostname) || '').toLowerCase();
  if (!host) return true;
  const isPrivateIp = /^192\.168\./.test(host) || /^10\./.test(host) ||
    /^172\.(1[6-9]|2\d|3[01])\./.test(host) || host === 'localhost' || host === '127.0.0.1' ||
    host.endsWith('.local');
  return !isPrivateIp;
}

function getDirectBaseUrl() {
  if (!isFileOrRemoteHost()) return '';
  let u = String(lsGet('mh_direct_url', 'http://192.168.4.1') || '').trim();
  if (!u) u = 'http://192.168.4.1';
  u = u.replace(/\/+$/, '');
  if (!/^https?:\/\//i.test(u)) u = 'http://' + u;
  return u;
}

function resolveDirectUrl(path) {
  if (/^https?:\/\//i.test(path)) return path;
  const base = getDirectBaseUrl();
  return base ? (base + path) : path;
}

function canAttemptDirectHttp() {
  if (!isFileOrRemoteHost()) return true;
  return (window.location.protocol !== 'https:');
}

function loadMqttProfile() {
  try {
    const raw = lsGet('mh_mqtt_profile', '');
    if (raw) {
      const obj = JSON.parse(raw);
      if (obj && obj.deviceId && obj.aesKeyHex && String(obj.aesKeyHex).length === 32) {
        _memMqttProf = obj;
        return obj;
      }
    }
  } catch {}
  return _memMqttProf;
}

function saveMqttProfileLocal(prof) {
  if (!prof || !prof.deviceId || !prof.aesKeyHex) return;
  _memMqttProf = Object.assign({}, prof);
  try { lsSet('mh_mqtt_profile', JSON.stringify(prof)); } catch {}
}

function encodePairingToken(prof) {
  const host = (prof.brokerHost || DEFAULT_MQTT_HOST).trim();
  const port = Number(prof.brokerPort || DEFAULT_MQTT_PORT);
  const wsUrl = (prof.wsUrl || DEFAULT_MQTT_WS_URL).trim();
  const user = String(prof.username || '').trim();
  const pfx = normalizeTopicPrefixJs(prof.topicPrefix);
  const baseUrl = String(prof.pwaBaseUrl || '').trim();
  // کد فشرده v2 برای لینک بسیار کوتاه و اسکن راحت‌تر QR
  const compact = {
    d: String(prof.deviceId || '').trim(),
    k: String(prof.aesKeyHex || '').trim().toLowerCase()
  };
  if (user) compact.u = user;
  if (prof.password) compact.p = String(prof.password);
  if (prof.webClientId) compact.c = String(prof.webClientId).trim();
  if (host && host !== DEFAULT_MQTT_HOST) compact.h = host;
  if (port && port !== DEFAULT_MQTT_PORT) compact.o = port;
  if (wsUrl && wsUrl !== DEFAULT_MQTT_WS_URL) compact.w = wsUrl;
  if (pfx && pfx !== user) compact.x = pfx;
  if (baseUrl && baseUrl !== DEFAULT_PWA_BASE_URL) compact.b = baseUrl;
  const b64 = btoa(unescape(encodeURIComponent(JSON.stringify(compact))));
  return '#mh=' + b64;
}

function decodePairingToken(rawText) {
  let txt = String(rawText || '').trim();
  const idx = txt.indexOf('#mh=');
  if (idx >= 0) txt = txt.slice(idx + 4);
  else if (txt.startsWith('mh=')) txt = txt.slice(3);
  txt = txt.split('&')[0].trim();
  if (!txt) return null;
  const json = decodeURIComponent(escape(atob(txt)));
  const p = JSON.parse(json);
  if (!p) return null;
  // پشتیبانی هم‌زمان از فرمت فشرده v2 (کلید d/k) و فرمت قبلی v1 (deviceId/aesKeyHex)
  const devId = String(p.d || p.deviceId || '').trim();
  const keyHex = String(p.k || p.aesKeyHex || '').trim().toLowerCase();
  if (!devId || keyHex.length !== 32) return null;
  const isV2 = !!(p.d && p.k);
  const user = String(p.u !== undefined ? p.u : (p.username || '')).trim();
  const pfxRaw = (p.x !== undefined) ? p.x : (p.topicPrefix !== undefined ? p.topicPrefix : (isV2 ? user : ''));
  return {
    wsUrl: (p.w || p.wsUrl || DEFAULT_MQTT_WS_URL).trim(),
    brokerHost: (p.h || p.brokerHost || DEFAULT_MQTT_HOST).trim(),
    brokerPort: Number(p.o || p.brokerPort || DEFAULT_MQTT_PORT),
    username: user,
    password: (p.p !== undefined ? p.p : (p.password || '')),
    deviceId: devId,
    aesKeyHex: keyHex,
    topicPrefix: normalizeTopicPrefixJs(pfxRaw),
    webClientId: String(p.c !== undefined ? p.c : (p.webClientId || '')).trim(),
    pwaBaseUrl: (p.b || p.pwaBaseUrl || DEFAULT_PWA_BASE_URL).trim()
  };
}

function absorbPairingHashFromUrl() {
  const h = window.location.hash || '';
  if (!h.includes('mh=')) return false;
  try {
    const prof = decodePairingToken(h);
    if (!prof) return false;
    saveMqttProfileLocal(prof);
    try { history.replaceState(null, '', window.location.pathname + window.location.search); } catch {}
    return true;
  } catch {
    return false;
  }
}

function updateConnModeBadge() {
  const el = document.getElementById('hdrConnModeBadge');
  const dot = document.getElementById('hdrLiveDot');
  if (dot) {
    dot.textContent = isConnectedNow ? 'زنده' : 'آفلاین';
    dot.className = isConnectedNow ? 'live-dot' : 'live-dot off';
  }
  if (el) {
    if (connMode === 'mqtt') {
      if (isConnectedNow && mqttClient && mqttClient.connected) {
        el.textContent = 'اینترنتی: متصل';
        el.className = 'net-chip conn-mqtt';
      } else if (mqttClient && mqttClient.connected) {
        el.textContent = mqttWaitTimedOut ? 'اینترنتی: ماژول قطع' : 'در انتظار ماژول';
        el.className = mqttWaitTimedOut ? 'net-chip err' : 'net-chip conn-wait';
      } else if (loadMqttProfile()) {
        el.textContent = mqttWaitTimedOut ? 'اینترنت: قطع' : 'انتظار اینترنت';
        el.className = mqttWaitTimedOut ? 'net-chip err' : 'net-chip conn-wait';
      } else {
        el.textContent = 'قطع ارتباط';
        el.className = 'net-chip err';
      }
    } else {
      if (isConnectedNow) {
        el.textContent = 'مستقیم: متصل';
        el.className = 'net-chip conn-direct';
      } else {
        el.textContent = 'مستقیم: قطع';
        el.className = 'net-chip err';
      }
    }
  }
  renderAppConnPrefBar();
}

function renderAppConnPrefBar() {
  const sel = document.getElementById('appConnPrefSelect');
  if (sel && sel.value !== appConnPref) sel.value = appConnPref;

  const netBox = document.getElementById('wifiDeviceNetInfo');
  if (netBox && !isConnectedNow) {
    const prefFa = appConnPref === 'direct' ? 'فقط مستقیم' : (appConnPref === 'mqtt' ? 'فقط اینترنتی' : 'خودکار (اول مستقیم، بعد اینترنت)');
    let stTxt = 'ارتباط با ماژول برقرار نیست';
    if (connMode === 'mqtt') {
      if (_mqttCloseReason === 'connack_2') stTxt = 'Client ID وب در پنل بروکر ثبت نشده یا نامعتبر است';
      else if (_mqttCloseReason === 'connack_4') stTxt = 'نام کاربری یا رمز کارگزار MQTT اشتباه است';
      else if (_mqttCloseReason === 'connack_5') stTxt = 'دسترسی رد شد (ممکن است سقف کلاینت پر یا تاپیک/Client ID غیرمجاز باشد)';
      else if (mqttClient && mqttClient.connected) stTxt = 'اینترنت شما وصل است، اما ماژول سالن آنلاین نیست';
      else if (loadMqttProfile()) stTxt = 'در حال برقراری ارتباط اینترنتی با کارگزار MQTT';
    }
    netBox.textContent = `مسیر اپ: ${prefFa} | وضعیت: ${stTxt}`;
  }
}

function setTxt(id, t) {
  const el = document.getElementById(id);
  if (el) el.textContent = t;
}

function resetDisconnectedUi() {
  ['sHallTemp', 'sHallHum', 'sDew', 'sChambTemp'].forEach(id => {
    const x = document.getElementById(id);
    if (x) { x.textContent = '--'; x.classList.remove('err'); }
  });
  setTxt('sChambHum', 'رطوبت: --');
  setTxt('sBedLabel', 'دمای فعلی بستر (ارتباط برقرار نیست):');
  setTxt('sBedRange', '-- تا --');
  const pb = document.getElementById('sBedProbes');
  if (pb) pb.innerHTML = '';
  buildActuatorSkeleton();
}

function enterDisconnectedUi(reasonMsg) {
  isConnectedNow = false;
  updateConnModeBadge();
  resetDisconnectedUi();
  const bar = document.getElementById('offlineReconnectBar');
  const txt = document.getElementById('offlineReconnectText');
  if (txt) txt.textContent = reasonMsg || 'ارتباط با ماژول برقرار نیست.';
  if (bar) bar.classList.remove('hidden');
}

function faNum(val) {
  if (val === null || val === undefined || val === '') return '--';
  return String(val).replace(/\d/g, d => FA_DIGITS[d]);
}

function faFixed(val, dec = 1) {
  if (val === null || val === undefined || Number.isNaN(Number(val))) return '--';
  return faNum(Number(val).toFixed(dec));
}

function enDigits(str) {
  if (str === null || str === undefined) return '';
  return String(str)
    .replace(/[۰-۹]/g, d => String('۰۱۲۳۴۵۶۷۸۹'.indexOf(d)))
    .replace(/[٠-٩]/g, d => String('٠١٢٣٤٥٦٧٨٩'.indexOf(d)))
    .replace(/٫/g, '.')
    .trim();
}

function pad2(n) {
  return String(n).padStart(2, '0');
}

function escHtml(s) {
  return String(s || '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

function formatMoney(n) {
  const num = Math.round(Number(n) || 0);
  const absFormatted = Math.abs(num).toLocaleString('en-US');
  return (num < 0 ? 'منفی ' : '') + faNum(absFormatted);
}

let toastTimer = null;
function showToast(msg, type = 'ok') {
  const el = document.getElementById('toast');
  if (!el) return;
  el.textContent = msg;
  el.className = 'toast ' + (type === 'err' ? 'err' : 'ok');
  if (toastTimer) clearTimeout(toastTimer);
  toastTimer = setTimeout(() => el.classList.add('hidden'), 3400);
}

function openModal(html) {
  document.getElementById('modalBox').innerHTML = html;
  document.getElementById('modalOverlay').classList.remove('hidden');
}

function closeModal() {
  document.getElementById('modalOverlay').classList.add('hidden');
  document.getElementById('modalBox').innerHTML = '';
  _twoStepDelState = null;
}

function openTwoStepDeleteModal(opts) {
  _twoStepDelState = opts;
  openModal(`
    <h3>${escHtml(opts.title || 'تأیید حذف (مرحله ۱ از ۲)')}</h3>
    <p>${opts.step1Html}</p>
    <div class="btn-row">
      <button class="btn danger-outline" onclick="advanceTwoStepDelete()">مرحله بعد: ادامه حذف</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

function advanceTwoStepDelete() {
  if (!_twoStepDelState) return;
  const st = _twoStepDelState;
  document.getElementById('modalBox').innerHTML = `
    <h3>${escHtml(st.title || 'تأیید نهایی حذف (مرحله ۲ از ۲)')}</h3>
    <div class="confirm-warn-box">${st.step2Warn}</div>
    <label class="confirm-chk-row">
      <input type="checkbox" class="chk" id="delStep2Chk" onchange="document.getElementById('delStep2Btn').disabled = !this.checked">
      <span>کاملاً مطمئن هستم؛ این عملیات قابل بازگشت نیست</span>
    </label>
    <div class="btn-row mt-8">
      <button id="delStep2Btn" class="btn danger" disabled onclick="executeTwoStepDelete()">${escHtml(st.confirmText || 'تأیید نهایی و حذف')}</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `;
}

async function executeTwoStepDelete() {
  const fn = _twoStepDelState && _twoStepDelState.onConfirm;
  closeModal();
  if (typeof fn === 'function') await fn();
}

// =====================================================================
// ارتباط امن با کنترلر (REST مستقیم + پل رمزگذاری‌شده MQTT)
// =====================================================================
function parseJsonSafe(raw) {
  if (!raw) return {};
  if (typeof raw === 'object') return raw;
  try { return JSON.parse(raw); } catch { return {}; }
}

function mqttSendCmd(payload, timeoutMs = 14000) {
  return new Promise((resolve) => {
    if (!mqttClient || !mqttClient.connected) {
      resolve({ ok: false, message: 'اتصال اینترنتی با کارگزار MQTT برقرار نیست.' });
      return;
    }
    const baseSeq = Math.max(mqttSeq, mqttServerCsq);
    mqttSeq = baseSeq + 1;
    const seq = mqttSeq;
    const pkt = Object.assign({ bid: mqttBootId, seq, pin: mqttPin || '' }, payload);

    const timer = setTimeout(() => {
      mqttRpcChunks.delete(seq);
      if (mqttPendingAcks.has(seq)) {
        mqttPendingAcks.delete(seq);
        resolve({ ok: false, message: 'پاسخی از دستگاه دریافت نشد؛ آنلاین بودن اینترنت سالن را بررسی کنید.' });
      }
    }, timeoutMs);
    mqttPendingAcks.set(seq, { resolve, timer });

    if (!mqttClient.publish('cmd', pkt)) {
      clearTimeout(timer);
      mqttRpcChunks.delete(seq);
      mqttPendingAcks.delete(seq);
      resolve({ ok: false, message: 'ارسال فرمان از طریق اینترنت ناموفق بود.' });
    }
  });
}

function splitUtf8SafeChunks(str, maxChars = 420) {
  const out = [];
  let i = 0;
  while (i < str.length) {
    let end = Math.min(str.length, i + maxChars);
    if (end < str.length && end > i) {
      const code = str.charCodeAt(end - 1);
      if (code >= 0xD800 && code <= 0xDBFF) end--;
    }
    if (end <= i) end = Math.min(str.length, i + 1);
    out.push(str.slice(i, end));
    i = end;
  }
  return out;
}

let _rpcSendChain = Promise.resolve();
function mqttSendRpc(pathOnly, qsStr = '', bodyObj = null, timeoutMs = 16000) {
  const task = _rpcSendChain.then(async () => {
    const bodyStr = (bodyObj && typeof bodyObj === 'object' && Object.keys(bodyObj).length > 0)
      ? JSON.stringify(bodyObj)
      : (typeof bodyObj === 'string' ? bodyObj : '');

    if (bodyStr.length <= 700) {
      return mqttSendCmd({ op: 'rpc', path: pathOnly, q: qsStr || '', body: bodyStr }, timeoutMs);
    }

    const chunks = splitUtf8SafeChunks(bodyStr, 420);
    const upId = ((Date.now() & 0xFFFFFF) >>> 0) || 1;
    let lastRes = { ok: false, message: 'خطا در ارسال قطعات اطلاعات.' };
    for (let i = 0; i < chunks.length; i++) {
      lastRes = await mqttSendCmd({
        op: 'rpc_up',
        upId,
        p: i,
        n: chunks.length,
        path: pathOnly,
        q: qsStr || '',
        d: chunks[i]
      }, timeoutMs);
      if (!lastRes || !lastRes.ok) return lastRes;
    }
    return lastRes;
  });
  _rpcSendChain = task.catch(() => {});
  return task;
}

function sendMqttControlMsg(op, extra = {}) {
  if (!mqttClient || !mqttClient.connected) return false;
  const baseSeq = Math.max(mqttSeq, mqttServerCsq);
  mqttSeq = baseSeq + 1;
  return mqttClient.publish('cmd', Object.assign({ bid: mqttBootId, seq: mqttSeq, op, pin: mqttPin || '' }, extra));
}

async function apiCallViaMqtt(url, opts = {}) {
  const parts = String(url || '').split('?');
  const pathOnly = parts[0];
  const qsStr = parts[1] || '';
  const qs = new URLSearchParams(qsStr);
  const body = parseJsonSafe(opts.body);
  const tMs = opts.timeoutMs || 16000;

  if (pathOnly === '/api/cmd/relay') return mqttSendCmd(Object.assign({ op: 'relay' }, body));
  if (pathOnly === '/api/cmd/servo') return mqttSendCmd(Object.assign({ op: 'servo' }, body));
  if (pathOnly === '/api/cmd/visit') return mqttSendCmd(Object.assign({ op: 'visit' }, body));
  if (pathOnly === '/api/cmd/ack') return mqttSendCmd({ op: 'ack' });
  if (pathOnly === '/api/cmd/rescan') return mqttSendCmd({ op: 'rescan' });
  if (pathOnly === '/api/cmd/config') return mqttSendCmd({ op: 'config', patch: body });
  if (pathOnly === '/api/cmd/reset') return mqttSendCmd({ op: 'reset' });
  if (pathOnly === '/api/cmd/aux') return mqttSendCmd({ op: 'aux_cfg', patch: body });
  if (pathOnly === '/api/rtc/set') return mqttSendCmd(Object.assign({ op: 'rtc_set' }, body));
  if (pathOnly === '/api/cmd/buzzer') return mqttSendCmd({ op: 'buzzer' });
  if (pathOnly === '/api/sms/test') return mqttSendCmd(Object.assign({ op: 'sms_test' }, body));
  if (pathOnly === '/api/sms/ussd') return mqttSendCmd(Object.assign({ op: 'ussd' }, body));
  if (pathOnly === '/api/programs/run') return mqttSendCmd({ op: 'prog_run', fileId: body.fileId || '' });
  if (pathOnly === '/api/programs/clear') return mqttSendCmd({ op: 'prog_clear' });
  if (pathOnly === '/api/stats') {
    const dKey = String(qs.get('days') || '1');
    const r = mqttCachedStats[dKey];
    if (!r) {
      if (mqttClient && mqttClient.connected && Object.keys(mqttCachedStats).length === 0) {
        sendMqttControlMsg('req_stats');
      }
      return mqttSendRpc(pathOnly, qsStr, null, tMs);
    }
    return {
      ok: true,
      days: Number(dKey),
      valid: !!r.v,
      tMin: r.tMin,
      tMinTime: r.tMinT,
      tMax: r.tMax,
      tMaxTime: r.tMaxT,
      hMin: r.hMin,
      hMinTime: r.hMinT,
      hMax: r.hMax,
      hMaxTime: r.hMaxT,
      bedMin: r.bMin,
      bedMinTime: r.bMinT,
      bedMax: r.bMax,
      bedMaxTime: r.bMaxT
    };
  }
  if (pathOnly === '/api/logs') {
    const useSd = (qs.get('sd') === '1' || !!qs.get('from') || !!qs.get('to'));
    if (useSd) {
      return mqttSendRpc(pathOnly, qsStr, null, tMs);
    }
    return mqttSendCmd({
      op: 'req_logs',
      cat: qs.has('cat') ? parseInt(qs.get('cat'), 10) : -1,
      ch: qs.has('ch') ? parseInt(qs.get('ch'), 10) : -1,
      from: qs.get('from') || '',
      to: qs.get('to') || ''
    });
  }
  // تمامی امکانات مدیریتی، وای‌فای، دوره‌ها، برنامه‌ها، مالی، یادداشت، صندوق پیامک و پشتیبان از طریق پل امن RPC
  return mqttSendRpc(pathOnly, qsStr, (opts.method === 'POST' || Object.keys(body).length > 0) ? body : null, tMs);
}

async function apiCall(url, opts = {}) {
  if (connMode === 'mqtt') {
    return apiCallViaMqtt(url, opts);
  }
  const headers = Object.assign({}, opts.headers || {});
  if (authToken) headers['X-Auth-Token'] = authToken;
  const fetchOpts = Object.assign({}, opts, { headers });
  if (fetchOpts.body && typeof fetchOpts.body === 'object') {
    headers['Content-Type'] = 'application/json';
    fetchOpts.body = JSON.stringify(fetchOpts.body);
  }
  let tid = null;
  if (opts.timeoutMs && typeof AbortController !== 'undefined') {
    const ctrl = new AbortController();
    fetchOpts.signal = ctrl.signal;
    tid = setTimeout(() => ctrl.abort(), opts.timeoutMs);
  }
  let res;
  try {
    res = await fetch(resolveDirectUrl(url), fetchOpts);
  } finally {
    if (tid) clearTimeout(tid);
  }
  if (res.status === 401) {
    authToken = '';
    lsDel('mh_token');
    document.getElementById('loginOverlay').classList.remove('hidden');
    throw new Error('نیاز به ورود');
  }
  const text = await res.text();
  try {
    return JSON.parse(text);
  } catch {
    return { ok: false, message: text || 'خطا در پاسخ دستگاه' };
  }
}

const EYE_OPEN_SVG = '<svg viewBox="0 0 24 24"><path d="M12 4.5C7 4.5 2.73 7.61 1 12c1.73 4.39 6 7.5 11 7.5s9.27-3.11 11-7.5c-1.73-4.39-6-7.5-11-7.5zM12 17a5 5 0 1 1 0-10 5 5 0 0 1 0 10zm0-8a3 3 0 1 0 0 6 3 3 0 0 0 0-6z"/></svg>';
const EYE_OFF_SVG = '<svg viewBox="0 0 24 24"><path d="M12 7c2.76 0 5 2.24 5 5 0 .65-.13 1.26-.36 1.83l2.92 2.92c1.51-1.26 2.7-2.89 3.43-4.75-1.73-4.39-6-7.5-11-7.5-1.4 0-2.74.25-3.98.7l2.16 2.16C10.74 7.13 11.35 7 12 7zM2 4.27l2.28 2.28.46.46A11.8 11.8 0 0 0 1 12c1.73 4.39 6 7.5 11 7.5 1.55 0 3.03-.3 4.38-.84l.42.42L19.73 22 21 20.73 3.27 3 2 4.27zM7.53 9.8l1.55 1.55c-.05.21-.08.43-.08.65 0 1.66 1.34 3 3 3 .22 0 .44-.03.65-.08l1.55 1.55c-.67.33-1.41.53-2.2.53-2.76 0-5-2.24-5-5 0-.79.2-1.53.53-2.2z"/></svg>';

function initPassEyes() {
  document.querySelectorAll('.btn-eye').forEach(btn => { btn.innerHTML = EYE_OPEN_SVG; });
}

function togglePassVis(inputId, btn) {
  const inp = document.getElementById(inputId);
  if (!inp) return;
  const show = (inp.type === 'password');
  inp.type = show ? 'text' : 'password';
  if (btn) btn.innerHTML = show ? EYE_OFF_SVG : EYE_OPEN_SVG;
}

function translateMqttState(m) {
  const prev = latestStatus || {};
  const dc = Object.assign({
    logIntervalMin: 5, autoSyncTime: false,
    shtHallTempOffset: 0, shtHallHumOffset: 0,
    shtChamberTempOffset: 0, shtChamberHumOffset: 0,
    ds18b20Offsets: [0, 0, 0],
    relayMinOnTimeSec: 5, relayMinOffTimeSec: 5,
    wifiAlwaysOn: true, wifiAutoOffMin: 0, apSsid: '', wifiSsid: '',
    buzzerKeyClick: true, buzzerAlarm: true, oledAutoReturnSec: 90, oledStandbyMin: 5,
    oledWakeOnAlarm: true, oledWakeOnOutOfRange: true,
    smsAuthNumbers: ['', '', ''], smsPersian: true,
    smsAlertCompost: true, smsAlertSensor: true, smsAlertTempExtreme: true,
    alarmHallTempMin: 10, alarmHallTempMax: 28, smsAlertPower: true,
    smsVoiceCallEnable: true, smsRetry1Min: 10, smsRetry2Min: 30, simUssdCode: '*140*11#'
  }, prev.deviceConfig || {});

  const ac = mqttCachedCfg.ac || prev.activeConfig || {
    compostTempMax: 28, visitModeDurationMin: 20,
    enableTempControl: true, enableHumidityControl: true, enableCO2VentControl: true, enableCirculationControl: false,
    tempMin: 17, tempMax: 19, tempHysteresis: 0.5, heatHysteresis: 0.5, chamberDiffMin: 2,
    heatStepPercent: 10, heatStepIntervalSec: 180, heaterPostPurgeSec: 120,
    mistMode: 0, humidityMin: 88, humidityMax: 92, humidityMaxCritical: 95,
    mistPulseOnSec: 15, mistPulseWaitMin: 3, mistLockWithPump: false, mistLockWithHeat: false,
    pumpInCool: true, pumpInHeat: false, pumpInCirc: false, pumpToFanOnDelaySec: 60, fanToPumpOffDelaySec: 5,
    freshAirFollowCooler: true, freshAirPostDelaySec: 60,
    exhaustMode: 2, exhDehumEnable: true, exhDehumPulseSec: 30, coolerToExhOnDelaySec: 15, exhOffDelaySec: 0,
    cycleVentOnSec: 120, cycleVentOffSec: 600, cycleCircOnSec: 60, cycleCircOffSec: 300,
    auxCoolEnable: false, auxCoolTempOffset: 2.5,
    lightTimerEnable: false, lightOnHour: 8, lightOnMin: 0, lightOffHour: 20, lightOffMin: 0
  };

  const auxCfg = mqttCachedCfg.aux || prev.auxConfig || {
    roomTempSource: 0, roomTempMin: 5, roomTempMax: 40, roomTempOffset: 0,
    roomTempAlertSms: true, roomTempAlertCall: false, roomTempAlertBuzzer: true,
    callRedialMin: 2, digitalCooldownMin: 5, stopCallOnReject: true, inputs: []
  };

  const alm = Number(m.alm || 0);
  const hw = Number(m.hw || 0);
  const ar = Number(m.ar || 0);
  const ag = Number(m.ag || 0);
  const rm = Array.isArray(m.rm) ? m.rm : [1, 1, 1, 1, 1, 1, 1, 1];
  const rs = Array.isArray(m.rs) ? m.rs : [0, 0, 0, 0, 0, 0, 0, 0];
  const prof = loadMqttProfile() || {};

  const wnmNow = (m.wnm !== undefined) ? Number(m.wnm) : (prev.wifiNetMode !== undefined ? prev.wifiNetMode : 0);
  const wraNow = (m.wra !== undefined) ? !!m.wra : (wnmNow !== 3);
  const wstNow = (m.wst !== undefined) ? !!m.wst : false;
  const keepStaCreds = wraNow && wstNow && (wnmNow === 0 || wnmNow === 2);

  return {
    ok: true,
    uptimeSec: Number(m.up || 0),
    freeHeapBytes: Number(m.kb || 0) * 1024,
    ipAddress: m.ip || '',
    wifiNetMode: wnmNow,
    wifiStaConnected: wstNow,
    wifiRadioOn: wraNow,
    staSsid: keepStaCreds ? (prev.staSsid || '') : '',
    staPass: keepStaCreds ? (prev.staPass || '') : '',
    apClientCount: wraNow ? Number(prev.apClientCount || 0) : 0,
    climateState: Number(m.clm || 0),
    visitModeActive: !!m.vis,
    visitTimeRemainingSec: Number(m.vr || 0),
    hasActiveCycle: !!m.cyc,
    activeCycleDate: m.cd || '',
    activeProgramFileId: m.pf || '',
    activeProgramName: m.pn || '',
    isProgramModified: !!m.pm,
    alerts: {
      compostOverheat: !!(alm & (1 << 0)),
      compostCoolerManualOff: !!(alm & (1 << 1)),
      sensorFailure: !!(alm & (1 << 2)),
      hallTempExtreme: !!(alm & (1 << 3)),
      mainsCut: !!(alm & (1 << 4)),
      auxRoomTemp: !!(alm & (1 << 5)),
      auxRoomSensorFail: !!(alm & (1 << 6)),
      auxDigitalMask: (alm >> 8) & 0x07,
      acknowledged: !!m.ack
    },
    hardware: {
      oled: !!(hw & (1 << 0)),
      shtHall: !!(hw & (1 << 1)),
      shtChamber: !!(hw & (1 << 2)),
      rtc: !!(hw & (1 << 3)),
      pcf8574: !!(hw & (1 << 4)),
      sdCard: !!(hw & (1 << 5)),
      sim800l: !!(hw & (1 << 6)),
      bedSensors: !!(hw & (1 << 7)),
      auxTempProbe: !!(hw & (1 << 8))
    },
    sim: Object.assign({}, prev.sim || {}, {
      netState: Number(m.sn || 0),
      signalBars: Number(m.sb || 0),
      operatorName: m.so || ''
    }),
    sensors: {
      hallTemp: Number(m.ht || 0),
      hallHumidity: Number(m.hh || 0),
      hallDewPoint: Number(m.dp || 0),
      hallValid: !!m.hv,
      chamberTemp: Number(m.ct || 0),
      chamberHumidity: Number(m.ch || 0),
      chamberValid: !!m.cv,
      bedCount: Number(m.bc || 0),
      bedTemps: Array.isArray(m.bt) ? m.bt : [0, 0, 0],
      bedMin: Number(m.bm || 0),
      bedMax: Number(m.bx || 0),
      bedValid: !!m.bv,
      jalaliDate: m.dt || '--/--/--',
      timeString: (m.tm || '--:--') + ':00',
      mainsPowerOk: !!m.pw,
      hasUpsModule: !!m.ups,
      auxRoomTemp: Number(m.at || 0),
      auxRoomTempValid: !!m.av,
      auxInputRaw: [!!(ar & 1), !!(ar & 2), !!(ar & 4)],
      auxInputTriggered: [!!(ag & 1), !!(ag & 2), !!(ag & 4)]
    },
    actuators: {
      modes: rm,
      states: rs,
      heatDemandPercent: Number(m.hd || 0),
      servoEstimatedPos: Number(m.sp || 0),
      servoPowerRelay: false,
      servoMoving: false,
      swMinHit: !!m.smin,
      swMaxHit: !!m.smax,
      servoStallError: !!(alm & (1 << 7))
    },
    activeConfig: ac,
    deviceConfig: dc,
    auxConfig: auxCfg,
    mqtt: {
      connected: !!(mqttClient && mqttClient.connected),
      enabled: true,
      brokerHost: prof.brokerHost || DEFAULT_MQTT_HOST,
      brokerPort: prof.brokerPort || DEFAULT_MQTT_PORT,
      wsUrl: prof.wsUrl || DEFAULT_MQTT_WS_URL,
      username: prof.username || '',
      hasPassword: !!prof.password,
      deviceId: prof.deviceId || '',
      aesKeyHex: prof.aesKeyHex || '',
      topicPrefix: prof.topicPrefix || '',
      webClientId: prof.webClientId || '',
      pwaBaseUrl: prof.pwaBaseUrl || DEFAULT_PWA_BASE_URL,
      exactClientId: prof.exactClientId !== false,
      statusText: (mqttClient && mqttClient.connected) ? 'متصل از طریق اینترنت رمزگذاری‌شده' : 'در حال اتصال به سرور اینترنتی...'
    }
  };
}

function applyMqttStatusToUi(isInitial) {
  if (!latestStatus) return;
  const st = latestStatus;
  renderHeaderAndAlerts(st);
  renderSensors(st);
  updateActuatorsLive(st, isInitial);
  renderLogIntervalBar(st.deviceConfig.logIntervalMin);
  if (currentTab === 2) {
    renderCycleControls();
    evLogTick = (evLogTick + 1) % 3;
    const evAcc = document.getElementById('acc-evlog');
    if (evLogTick === 0 && !evLogFrom && !evLogTo && evAcc && evAcc.classList.contains('open')) loadEventLogs();
  }
  if (currentTab === 4) {
    renderSystemHealth(st);
    renderAuxLiveStates(st);
    updateSettingsSummaries(st);
  }
  if (isInitial) syncSettingsInputs(st);
}

function stopMqttTransport() {
  if (mqttReconnectTimer) { clearTimeout(mqttReconnectTimer); mqttReconnectTimer = null; }
  if (_mqttStateWaitTimer) { clearTimeout(_mqttStateWaitTimer); _mqttStateWaitTimer = null; }
  if (mqttClient) { mqttClient.close(); mqttClient = null; }
  mqttPendingAcks.forEach((p) => { clearTimeout(p.timer); });
  mqttPendingAcks.clear();
}

function startMqttTransport(prof) {
  if (typeof window.MqttCryptoBridge === 'undefined') {
    showToast('ماژول رمزنگاری MQTT بارگذاری نشده است.', 'err');
    return;
  }
  stopMqttTransport();
  connMode = 'mqtt';
  isConnectedNow = false;
  mqttWaitTimedOut = false;
  _mqttCloseReason = '';
  mqttLastStateAt = 0;
  updateConnModeBadge();

  mqttClient = new window.MqttCryptoBridge.MqttWsClient();
  let hadInitialState = false;
  let pinAutoCheckSent = false;

  const ensureMqttPinPrompt = () => {
    const sub = document.getElementById('loginSubText');
    if (sub) sub.textContent = 'این دستگاه دارای قفل ۴ رقمی است؛ رمز روی خود کنترلر بررسی می‌شود.';
    document.getElementById('loginOverlay').classList.remove('hidden');
  };

  mqttClient.onOpen = () => {
    mqttWaitTimedOut = false;
    _mqttCloseReason = '';
    updateConnModeBadge();
    sendMqttControlMsg('ping');
    sendMqttControlMsg('req_full');
    if (_mqttStateWaitTimer) clearTimeout(_mqttStateWaitTimer);
    _mqttStateWaitTimer = setTimeout(() => {
      if (connMode === 'mqtt' && !isConnectedNow) {
        mqttWaitTimedOut = true;
        enterDisconnectedUi('اینترنت شما وصل است، اما ماژول سالن آنلاین نیست.');
      }
    }, 5500);
  };

  mqttClient.onClose = (reason = '') => {
    isConnectedNow = false;
    mqttWaitTimedOut = true;
    _mqttCloseReason = String(reason || '');
    updateConnModeBadge();
    if (connMode !== 'mqtt') return;
    let msg = 'ارتباط اینترنتی با سرور / ماژول برقرار نیست.';
    let retryMs = 4500;
    if (_mqttCloseReason === 'connack_2') {
      msg = 'Client ID وب در پنل بروکر ثبت نشده یا نامعتبر است.';
      retryMs = 9000;
    } else if (_mqttCloseReason === 'connack_4') {
      msg = 'نام کاربری یا رمز کارگزار MQTT اشتباه است.';
      retryMs = 12000;
    } else if (_mqttCloseReason === 'connack_5') {
      msg = 'دسترسی رد شد: ممکن است ظرفیت ۲ کلاینت رایگان پر باشد (تب دیگر را ببندید) یا Client ID مجاز نباشد.';
      retryMs = 9000;
    }
    enterDisconnectedUi(msg);
    if (mqttReconnectTimer) clearTimeout(mqttReconnectTimer);
    mqttReconnectTimer = setTimeout(() => {
      const latestProf = loadMqttProfile();
      if (connMode === 'mqtt' && latestProf && mqttClient) {
        mqttClient.connect(latestProf);
      }
    }, retryMs);
  };

  mqttClient.onMessage = (topic, obj, isRetained) => {
    if (!obj || typeof obj !== 'object') return;
    if (topic.endsWith('/state')) {
      const incomingBid = Number(obj.bid || 0);
      if (incomingBid && incomingBid !== mqttBootId) {
        mqttBootId = incomingBid;
        mqttSeq = 0;
        mqttDevLoadedOnce = false;
      }
      mqttServerCsq = Number(obj.csq || 0);
      // پیام ذخیره شده قدیمی روی سرور (Retained) به معنای آنلاین بودن لحظه‌ای ماژول نیست
      if (isRetained && !isConnectedNow) {
        sendMqttControlMsg('ping');
        return;
      }
      mqttLastStateAt = Date.now();
      isConnectedNow = true;
      mqttWaitTimedOut = false;
      if (_mqttStateWaitTimer) { clearTimeout(_mqttStateWaitTimer); _mqttStateWaitTimer = null; }
      document.getElementById('offlineReconnectBar').classList.add('hidden');
      const lp = !!obj.lp;
      authRequired = lp;
      const btnOut = document.getElementById('btnLogout');
      if (btnOut) btnOut.classList.toggle('hidden', !lp);
      if (lp && !mqttPinVerified) {
        if (mqttPin && !pinAutoCheckSent) {
          pinAutoCheckSent = true;
          mqttSendCmd({ op: 'auth_pin', pin: mqttPin }).then((r) => {
            if (r && r.ok) {
              mqttPinVerified = true;
              document.getElementById('loginOverlay').classList.add('hidden');
              if (currentTab === 4) loadDevConfigRemote();
            } else {
              mqttPin = '';
              ssDel('mh_mqtt_pin');
              ensureMqttPinPrompt();
            }
          });
        } else if (!mqttPin) {
          ensureMqttPinPrompt();
        }
      } else if (!lp) {
        mqttPinVerified = true;
        document.getElementById('loginOverlay').classList.add('hidden');
      }
      latestStatus = translateMqttState(obj);
      if (latestStatus && latestStatus.deviceConfig) latestStatus.deviceConfig.hasPassword = lp;
      applyMqttStatusToUi(!hadInitialState);
      hadInitialState = true;
    } else if (topic.endsWith('/cfg')) {
      if (obj.bid && obj.bid !== mqttBootId) { mqttBootId = obj.bid; mqttSeq = 0; }
      if (obj.ac) mqttCachedCfg.ac = obj.ac;
      if (obj.aux) mqttCachedCfg.aux = obj.aux;
      if (Array.isArray(obj.progs)) mqttCachedCfg.progs = obj.progs;
      if (!isRetained && latestStatus) {
        if (obj.ac) latestStatus.activeConfig = obj.ac;
        if (obj.aux) latestStatus.auxConfig = obj.aux;
        applyMqttStatusToUi(false);
        if (currentTab === 4) updateSettingsSummaries(latestStatus);
        if (currentTab === 1) loadPrograms();
      }
    } else if (topic.endsWith('/progs')) {
      if (Array.isArray(obj.progs)) {
        mqttCachedCfg.progs = obj.progs;
        if (currentTab === 1) loadPrograms();
      }
    } else if (topic.endsWith('/stats')) {
      if (obj.d && typeof obj.d === 'object') {
        mqttCachedStats = obj.d;
        if (!isRetained && currentTab === 0) loadStatsExtremes(selectedStatsDays);
      }
    } else if (topic.endsWith('/dev')) {
      const rq = Number(obj.reqSeq || 0);
      if (latestStatus && obj.deviceConfig) {
        latestStatus.deviceConfig = obj.deviceConfig;
        if (obj.wifiNetMode !== undefined) latestStatus.wifiNetMode = Number(obj.wifiNetMode);
        if (obj.apIdleOffMin !== undefined) latestStatus.apIdleOffMin = Number(obj.apIdleOffMin);
        if (obj.staConnected !== undefined) latestStatus.wifiStaConnected = !!obj.staConnected;
        if (obj.staSsid !== undefined) latestStatus.staSsid = obj.staSsid;
        if (obj.staPass !== undefined) latestStatus.staPass = obj.staPass;
        if (obj.apClientCount !== undefined) latestStatus.apClientCount = Number(obj.apClientCount || 0);
        if (obj.mac) latestStatus.macAddress = obj.mac;
        if (obj.sim) latestStatus.sim = Object.assign({}, latestStatus.sim || {}, obj.sim);
        if (latestStatus.mqtt) {
          if (obj.topicPrefix !== undefined) latestStatus.mqtt.topicPrefix = obj.topicPrefix;
          if (obj.webClientId !== undefined) latestStatus.mqtt.webClientId = obj.webClientId;
          if (obj.pwaBaseUrl !== undefined) latestStatus.mqtt.pwaBaseUrl = obj.pwaBaseUrl || DEFAULT_PWA_BASE_URL;
          if (obj.exactClientId !== undefined) latestStatus.mqtt.exactClientId = !!obj.exactClientId;
        }
        mqttWifiBank = Array.isArray(obj.wifiBank) ? obj.wifiBank : [];
        mqttDevLoadedOnce = true;
        syncSettingsInputs(latestStatus);
      }
      if (rq && mqttPendingAcks.has(rq)) {
        const p = mqttPendingAcks.get(rq);
        clearTimeout(p.timer);
        mqttPendingAcks.delete(rq);
        p.resolve({ ok: true });
      }
    } else if (topic.endsWith('/rpc')) {
      const rq = Number(obj.reqSeq || 0);
      if (!rq || !mqttPendingAcks.has(rq)) return;
      const p = mqttPendingAcks.get(rq);
      const part = Number(obj.p || 0);
      const total = Math.max(1, Number(obj.n || 1));
      const chunk = (obj.d !== undefined) ? String(obj.d) : '';
      let st = mqttRpcChunks.get(rq);
      if (!st || st.total !== total) {
        st = { parts: new Array(total), received: 0, total };
        mqttRpcChunks.set(rq, st);
      }
      if (part >= 0 && part < total && st.parts[part] === undefined) {
        st.parts[part] = chunk;
        st.received++;
      }
      clearTimeout(p.timer);
      if (st.received >= st.total) {
        mqttRpcChunks.delete(rq);
        mqttPendingAcks.delete(rq);
        try {
          p.resolve(JSON.parse(st.parts.join('')));
        } catch {
          p.resolve({ ok: false, message: 'پاسخ دریافتی از دستگاه کامل نیست.' });
        }
      } else {
        p.timer = setTimeout(() => {
          mqttRpcChunks.delete(rq);
          if (mqttPendingAcks.has(rq)) {
            mqttPendingAcks.delete(rq);
            p.resolve({ ok: false, message: 'دریافت بقیه قطعات پاسخ با تاخیر مواجه شد.' });
          }
        }, 14000);
      }
    } else if (topic.endsWith('/logs')) {
      const rq = Number(obj.reqSeq || 0);
      if (mqttPendingAcks.has(rq)) {
        const p = mqttPendingAcks.get(rq);
        clearTimeout(p.timer);
        mqttPendingAcks.delete(rq);
        p.resolve({ ok: !!obj.ok, source: obj.source || 'ram', logs: Array.isArray(obj.logs) ? obj.logs : [] });
      }
    } else if (topic.endsWith('/ack')) {
      if (obj.op === 'auth_required') {
        mqttPinVerified = false;
        mqttPin = '';
        ssDel('mh_mqtt_pin');
        ensureMqttPinPrompt();
      }
      const rq = Number(obj.reqSeq || 0);
      if (mqttPendingAcks.has(rq)) {
        const p = mqttPendingAcks.get(rq);
        clearTimeout(p.timer);
        mqttPendingAcks.delete(rq);
        p.resolve({ ok: !!obj.ok, needsConfirm: !!obj.needsConfirm, message: obj.msg || '' });
      }
    }
  };

  mqttClient.connect(prof);
}

async function probeDirectAuth(timeoutMs = 1600) {
  const ctrl = (typeof AbortController !== 'undefined') ? new AbortController() : null;
  const tid = ctrl ? setTimeout(() => ctrl.abort(), timeoutMs) : null;
  try {
    const headers = authToken ? { 'X-Auth-Token': authToken } : {};
    const res = await fetch(resolveDirectUrl('/api/auth/status'), {
      headers,
      signal: ctrl ? ctrl.signal : undefined
    });
    if (!res.ok) throw new Error('HTTP ' + res.status);
    return await res.json();
  } finally {
    if (tid) clearTimeout(tid);
  }
}

async function tryUpgradeToDirectIfAuto() {
  if (_directUpgradeBusy || appConnPref !== 'auto' || connMode !== 'mqtt' || !canAttemptDirectHttp()) return;
  _directUpgradeBusy = true;
  try {
    const a = await probeDirectAuth(850);
    if (a && typeof a.authRequired !== 'undefined') {
      stopMqttTransport();
      connMode = 'direct';
      isConnectedNow = true;
      pollFailCount = 0;
      document.getElementById('offlineReconnectBar').classList.add('hidden');
      authRequired = !!a.authRequired;
      document.getElementById('btnLogout').classList.toggle('hidden', !authRequired);
      updateConnModeBadge();
      if (authRequired && !a.authenticated) {
        document.getElementById('loginOverlay').classList.remove('hidden');
      } else {
        document.getElementById('loginOverlay').classList.add('hidden');
        startDashboardLoop();
        showToast('اتصال مستقیم بدون اینترنت با ماژول برقرار شد.', 'ok');
      }
    }
  } catch {
  } finally {
    _directUpgradeBusy = false;
  }
}

function setAppConnPref(pref) {
  if (pref !== 'auto' && pref !== 'direct' && pref !== 'mqtt') pref = 'auto';
  appConnPref = pref;
  try { localStorage.setItem('mh_conn_pref', pref); } catch {}
  renderAppConnPrefBar();
  const lbl = pref === 'direct' ? 'فقط مستقیم (بدون اینترنت)'
            : (pref === 'mqtt' ? 'فقط اینترنتی (MQTT)' : 'خودکار (اولویت با مستقیم، سپس اینترنت)');
  showToast(`روش اتصال برنامه روی «${lbl}» تنظیم شد.`, 'ok');
  reconnectNow();
}

function saveDirectUrlSetting() {
  const el = document.getElementById('setDirectUrl');
  if (!el) return;
  let u = el.value.trim().replace(/\/+$/, '');
  if (u && !/^https?:\/\//i.test(u)) u = 'http://' + u;
  try {
    if (u) localStorage.setItem('mh_direct_url', u);
    else localStorage.removeItem('mh_direct_url');
  } catch {}
  el.value = getDirectBaseUrl() || 'http://192.168.4.1';
  showToast('نشانی مستقیم ماژول ذخیره شد.', 'ok');
  if (appConnPref !== 'mqtt') reconnectNow();
}

function scheduleOfflineRetry() {
  if (_offlineRetryTimer) clearTimeout(_offlineRetryTimer);
  _offlineRetryTimer = setTimeout(() => {
    if (!isConnectedNow && (connMode === 'direct' || appConnPref === 'auto')) {
      reconnectNow(true);
    }
  }, 4500);
}

async function reconnectNow(silent = false) {
  if (_offlineRetryTimer) { clearTimeout(_offlineRetryTimer); _offlineRetryTimer = null; }
  if (pollTimer) { clearInterval(pollTimer); pollTimer = null; }
  stopMqttTransport();
  isConnectedNow = false;
  pollFailCount = 0;

  const savedProf = loadMqttProfile();
  const pref = appConnPref;

  if (pref === 'mqtt') {
    if (savedProf) {
      document.getElementById('loginOverlay').classList.add('hidden');
      document.getElementById('btnLogout').classList.add('hidden');
      startMqttTransport(savedProf);
      startDashboardLoop();
      return;
    }
    connMode = 'mqtt';
    enterDisconnectedUi('کد اتصال اینترنتی هنوز وارد نشده است؛ از بخش تنظیمات کد را وارد کنید.');
    return;
  }

  // اولویت اول: مستقیم (در حالت خودکار یا فقط مستقیم)
  if (canAttemptDirectHttp()) {
    try {
      const a = await probeDirectAuth(1600);
      connMode = 'direct';
      isConnectedNow = true;
      updateConnModeBadge();
      document.getElementById('offlineReconnectBar').classList.add('hidden');
      authRequired = !!a.authRequired;
      document.getElementById('btnLogout').classList.toggle('hidden', !authRequired);
      if (authRequired && !a.authenticated) {
        document.getElementById('loginOverlay').classList.remove('hidden');
        return;
      }
      document.getElementById('loginOverlay').classList.add('hidden');
      startDashboardLoop();
      return;
    } catch {
      if (pref === 'direct') {
        connMode = 'direct';
        enterDisconnectedUi('ارتباط مستقیم با ماژول برقرار نیست.');
        if (!silent) showToast('ماژول در شبکه مستقیم در دسترس نیست.', 'err');
        scheduleOfflineRetry();
        return;
      }
    }
  } else if (pref === 'direct') {
    connMode = 'direct';
    enterDisconnectedUi('در آدرس HTTPS مرورگر، اتصال مستقیم فقط با باز کردن 192.168.4.1 یا نسخه فایل ممکن است.');
    return;
  }

  // اولویت دوم در حالت خودکار: اینترنت MQTT
  if (savedProf) {
    document.getElementById('loginOverlay').classList.add('hidden');
    document.getElementById('btnLogout').classList.add('hidden');
    startMqttTransport(savedProf);
    startDashboardLoop();
    return;
  }

  connMode = 'direct';
  enterDisconnectedUi('ارتباط با ماژول برقرار نیست.');
  scheduleOfflineRetry();
}

let _skelBuilt = false;
async function initAuthAndStart() {
  initPassEyes();
  if ('serviceWorker' in navigator && (window.location.protocol === 'http:' || window.location.protocol === 'https:')) {
    const hadCtrl = !!navigator.serviceWorker.controller;
    let swReloaded = false;
    navigator.serviceWorker.addEventListener('controllerchange', () => {
      if (hadCtrl && !swReloaded) {
        swReloaded = true;
        window.location.reload();
      }
    });
    navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' }).then(reg => {
      if (reg && reg.update) reg.update().catch(() => {});
    }).catch(() => {});
  }
  const hasNewHash = absorbPairingHashFromUrl();
  if (!_skelBuilt) {
    _skelBuilt = true;
    buildActuatorSkeleton();
    buildAuxInputsSkeleton();
  }
  const dirEl = document.getElementById('setDirectUrl');
  if (dirEl) dirEl.value = getDirectBaseUrl() || 'http://192.168.4.1';
  if (hasNewHash && appConnPref === 'direct') {
    appConnPref = 'auto';
    try { localStorage.setItem('mh_conn_pref', 'auto'); } catch {}
  }
  renderAppConnPrefBar();
  await reconnectNow(true);
}

async function doLogin() {
  const pw = enDigits(document.getElementById('loginPass').value);
  const errEl = document.getElementById('loginErr');
  errEl.classList.add('hidden');
  if (connMode === 'mqtt') {
    const res = await mqttSendCmd({ op: 'auth_pin', pin: pw });
    if (res && res.ok) {
      mqttPin = pw;
      mqttPinVerified = true;
      ssSet('mh_mqtt_pin', pw);
      document.getElementById('loginPass').value = '';
      document.getElementById('loginOverlay').classList.add('hidden');
      document.getElementById('btnLogout').classList.toggle('hidden', !authRequired);
      sendMqttControlMsg('req_full');
      if (currentTab === 4) loadDevConfigRemote();
      showToast('ورود امن اینترنتی تایید شد.', 'ok');
    } else {
      errEl.textContent = (res && res.message) || 'رمز عبور ۴ رقمی اشتباه است.';
      errEl.classList.remove('hidden');
    }
    return;
  }
  try {
    const res = await fetch(resolveDirectUrl('/api/auth/login'), {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({ password: pw })
    });
    const data = await res.json();
    if (res.ok && data.ok) {
      authToken = data.token || '';
      lsSet('mh_token', authToken);
      document.getElementById('loginPass').value = '';
      document.getElementById('loginOverlay').classList.add('hidden');
      document.getElementById('btnLogout').classList.toggle('hidden', !authRequired);
      startDashboardLoop();
    } else {
      errEl.textContent = data.message || 'رمز عبور اشتباه است.';
      errEl.classList.remove('hidden');
    }
  } catch {
    errEl.textContent = 'ارتباط با دستگاه برقرار نشد.';
    errEl.classList.remove('hidden');
  }
}

async function doLogout() {
  if (connMode === 'mqtt') {
    mqttPin = '';
    mqttPinVerified = false;
    ssDel('mh_mqtt_pin');
    document.getElementById('loginOverlay').classList.remove('hidden');
    return;
  }
  try { await apiCall('/api/auth/logout', { method: 'POST' }); } catch {}
  authToken = '';
  lsDel('mh_token');
  if (pollTimer) clearInterval(pollTimer);
  document.getElementById('loginOverlay').classList.remove('hidden');
}

function startDashboardLoop() {
  if (!_skelBuilt) {
    _skelBuilt = true;
    buildActuatorSkeleton();
    buildAuxInputsSkeleton();
  }
  updateConnModeBadge();
  if (pollTimer) clearInterval(pollTimer);
  if (connMode === 'mqtt') {
    let mqTick = 0;
    sendMqttControlMsg('ping');
    pollTimer = setInterval(() => {
      if (connMode === 'mqtt') {
        mqTick++;
        if (mqTick % 2 === 0) sendMqttControlMsg('ping');
        const staleMs = 85000;
        if (isConnectedNow && mqttLastStateAt && (Date.now() - mqttLastStateAt > staleMs)) {
          isConnectedNow = false;
          mqttWaitTimedOut = true;
          enterDisconnectedUi('اینترنت شما وصل است، اما ماژول سالن آنلاین نیست.');
        } else {
          updateConnModeBadge();
        }
        tryUpgradeToDirectIfAuto();
      }
    }, 8000);
    return;
  }
  refreshStatus(true);
  loadStatsExtremes(selectedStatsDays);
  pollTimer = setInterval(() => refreshStatus(false), 1200);
}

// =====================================================================
// نوار پیمایش و تب‌ها
// =====================================================================
function switchTab(idx, btn) {
  currentTab = idx;
  document.querySelectorAll('.tab-page').forEach((p, i) => p.classList.toggle('active', i === idx));
  document.querySelectorAll('.nav-btn').forEach((b, i) => b.classList.toggle('active', i === idx));
  if (idx === 1) {
    if (latestStatus && document.getElementById('newProgCompostMax')) {
      document.getElementById('newProgCompostMax').value = latestStatus.activeConfig.compostTempMax.toFixed(1);
    }
    loadPrograms();
  }
  if (idx === 2) {
    renderCycleControls();
    if (!activeCycleDetailId) loadCyclesList();
    const evAcc = document.getElementById('acc-evlog');
    if (evAcc && evAcc.classList.contains('open')) loadEventLogs();
  }
  if (idx === 3) populateJournalCycleSelector();
  if (idx === 4) {
    if (latestStatus) syncSettingsInputs(latestStatus);
    if (connMode === 'mqtt') loadDevConfigRemote();
  }
}

let _lastDevReqMs = 0;
function loadDevConfigRemote(force = false) {
  if (connMode !== 'mqtt' || !mqttClient || !mqttClient.connected) return;
  if (authRequired && !mqttPinVerified) return;
  const now = Date.now();
  if (!force && mqttDevLoadedOnce) return;
  if (now - _lastDevReqMs < 2500) return;
  _lastDevReqMs = now;
  mqttSendCmd({ op: 'req_dev' });
}

// =====================================================================
// وضعیت اقلیمی، هدر و سنسورها
// =====================================================================
const CLIMATE_LABELS = {
  0: { text: 'آماده‌باش (شرایط مطلوب)', cls: 'badge-idle' },
  1: { text: 'پیش‌خیس‌کردن پوشال کولر', cls: 'badge-purge' },
  2: { text: 'سرمایش سالن فعال', cls: 'badge-cool' },
  3: { text: 'گرمایش هوشمند فعال', cls: 'badge-heat' },
  4: { text: 'تخلیه حرارت اتاقک بخاری', cls: 'badge-purge' },
  5: { text: 'بحران دمای بستر (سرمایش فوری)', cls: 'badge-emrg' }
};

async function refreshStatus(isInitial = false) {
  if (connMode === 'mqtt') {
    sendMqttControlMsg('req_sync');
    return;
  }
  if (statusInFlight && !isInitial) return;
  statusInFlight = true;
  try {
    const st = await apiCall('/api/status', { timeoutMs: 2500 });
    const wasOff = !isConnectedNow;
    pollFailCount = 0;
    isConnectedNow = true;
    document.getElementById('offlineReconnectBar').classList.add('hidden');
    latestStatus = st;
    updateConnModeBadge();
    if (st.mqtt && st.mqtt.enabled && st.mqtt.deviceId && st.mqtt.aesKeyHex && st.mqtt.aesKeyHex.length === 32) {
      const existing = loadMqttProfile() || {};
      const pwKeep = (!st.mqtt.hasPassword) ? '' : ((existing.username === (st.mqtt.username || '')) ? (existing.password || '') : '');
      saveMqttProfileLocal({
        wsUrl: st.mqtt.wsUrl || DEFAULT_MQTT_WS_URL,
        brokerHost: st.mqtt.brokerHost || DEFAULT_MQTT_HOST,
        brokerPort: st.mqtt.brokerPort || DEFAULT_MQTT_PORT,
        username: st.mqtt.username || '',
        password: pwKeep,
        deviceId: st.mqtt.deviceId,
        aesKeyHex: st.mqtt.aesKeyHex,
        topicPrefix: st.mqtt.topicPrefix || '',
        webClientId: st.mqtt.webClientId || '',
        pwaBaseUrl: st.mqtt.pwaBaseUrl || DEFAULT_PWA_BASE_URL
      });
    }
    renderHeaderAndAlerts(st);
    renderSensors(st);
    updateActuatorsLive(st, isInitial);
    renderLogIntervalBar(st.deviceConfig.logIntervalMin);
    if (currentTab === 2) {
      renderCycleControls();
      evLogTick = (evLogTick + 1) % 3;
      const evAcc = document.getElementById('acc-evlog');
      if (evLogTick === 0 && !evLogFrom && !evLogTo && evAcc && evAcc.classList.contains('open')) loadEventLogs();
    }
    if (currentTab === 4) {
      renderSystemHealth(st);
      renderAuxLiveStates(st);
      updateSettingsSummaries(st);
    }
    if (isInitial || wasOff) {
      syncSettingsInputs(st);
      if (isInitial) checkAutoPhoneTimeSync(st);
    }
  } catch {
    pollFailCount++;
    if (pollFailCount >= 2) {
      const savedProf = loadMqttProfile();
      if (appConnPref === 'auto' && savedProf && connMode === 'direct') {
        isConnectedNow = false;
        showToast('ارتباط مستقیم قطع شد: انتقال خودکار به اینترنت (MQTT)...', 'ok');
        startMqttTransport(savedProf);
        startDashboardLoop();
        return;
      }
      enterDisconnectedUi('ارتباط مستقیم با ماژول برقرار نیست.');
    }
  } finally {
    statusInFlight = false;
  }
}

function renderHeaderAndAlerts(st) {
  const s = st.sensors;
  document.getElementById('hdrDateTime').textContent =
    faNum(s.jalaliDate || '----/--/--') + '  |  ' + faNum((s.timeString || '--:--').slice(0, 5));

  const badge = document.getElementById('hdrClimateBadge');
  if (st.visitModeActive) {
    const remMin = Math.ceil((st.visitTimeRemainingSec || 0) / 60);
    badge.textContent = `حالت بازدید (${faNum(remMin)} دقیقه)`;
    badge.className = 'badge badge-visit';
  } else {
    const meta = CLIMATE_LABELS[st.climateState] || CLIMATE_LABELS[0];
    badge.textContent = meta.text;
    badge.className = 'badge ' + meta.cls;
  }

  const visitBtn = document.getElementById('hdrVisitBtn');
  visitBtn.classList.toggle('active', !!st.visitModeActive);
  visitBtn.textContent = st.visitModeActive ? 'لغو حالت بازدید' : 'حالت بازدید سالن';

  const cycPill = document.getElementById('hdrCyclePill');
  cycPill.textContent = st.hasActiveCycle
    ? 'دوره فعال: ' + faNum(st.activeCycleDate)
    : 'بدون دوره کشت فعال (شروع)';

  const progPill = document.getElementById('hdrProgPill');
  if (st.activeProgramName) {
    progPill.textContent = 'برنامه: ' + st.activeProgramName + (st.isProgramModified ? ' (ویرایش‌شده)' : '');
    progPill.classList.remove('hidden');
  } else {
    progPill.classList.add('hidden');
  }

  const wb = document.getElementById('hdrWifiBadge');
  if (wb) {
    if (!st.wifiRadioOn || Number(st.wifiNetMode) === 3) { wb.textContent = 'شبکه خاموش'; wb.className = 'net-chip err'; }
    else if (st.wifiStaConnected) { wb.textContent = 'متصل به مودم'; wb.className = 'net-chip'; }
    else { wb.textContent = 'هات‌اسپات فعال'; wb.className = 'net-chip'; }
  }

  const sim = st.sim || {};
  const sb = document.getElementById('hdrSimBadge');
  const sBars = document.getElementById('hdrSimBars');
  const sTxt = document.getElementById('hdrSimText');
  if (sb && sBars && sTxt) {
    const bars = Number(sim.signalBars || 0);
    sBars.querySelectorAll('i').forEach((el, idx) => el.classList.toggle('on', sim.netState === 3 && idx < bars));
    if (sim.netState === 3) {
      sTxt.textContent = sim.operatorName ? sim.operatorName : 'متصل به شبکه';
      sb.className = 'net-chip';
    } else if (sim.netState === 2) {
      sTxt.textContent = 'بدون آنتن';
      sb.className = 'net-chip err';
    } else {
      sTxt.textContent = 'بدون سیم‌کارت';
      sb.className = 'net-chip err';
    }
  }

  const al = st.alerts || {};
  const banner = document.getElementById('hdrAlertBanner');
  const msgs = [];
  if (al.compostCoolerManualOff) {
    msgs.push('خطر فوری: دمای بستر بحرانی است ولی موتور کولر در حالت خاموش دستی قفل شده است!');
  } else if (al.compostOverheat) {
    msgs.push('دمای بستر کمپوست از سقف مجاز فراتر رفته است');
  }
  if (al.sensorFailure) msgs.push('خطا در خواندن سنسور دمای سالن');
  if (al.hallTempExtreme) msgs.push('دمای هوای سالن از بازه اضطراری خارج شده است');
  if (al.mainsCut) msgs.push('قطع برق شهر تشخیص داده شد');
  if (al.auxRoomSensorFail) msgs.push('خطا در خواندن سنسور دمای اتاق مجاور');
  else if (al.auxRoomTemp) msgs.push('دمای اتاق مجاور از بازه مجاز خارج شده است');
  const auxCfg = st.auxConfig || {};
  const auxInputs = auxCfg.inputs || [];
  for (let i = 0; i < 3; i++) {
    if ((Number(al.auxDigitalMask || 0) & (1 << i)) !== 0) {
      const nm = (auxInputs[i] && auxInputs[i].name) ? auxInputs[i].name : `حسگر کمکی ${faNum(i + 1)}`;
      msgs.push(`هشدار اتاق مجاور: ${nm}`);
    }
  }
  if (st.actuators && st.actuators.servoStallError) msgs.push('خطای گیرکردن موتور دریچه بخاری');

  if (msgs.length > 0 && !al.acknowledged) {
    document.getElementById('hdrAlertText').textContent = msgs.join(' | ');
    banner.classList.remove('hidden');
  } else {
    banner.classList.add('hidden');
  }
}

function renderSensors(st) {
  const s = st.sensors;
  const tEl = document.getElementById('sHallTemp');
  const hEl = document.getElementById('sHallHum');
  const dEl = document.getElementById('sDew');
  const cEl = document.getElementById('sChambTemp');
  const chHumEl = document.getElementById('sChambHum');

  if (s.hallValid) {
    tEl.textContent = faFixed(s.hallTemp, 1) + '°';
    tEl.classList.remove('err');
    hEl.textContent = faFixed(s.hallHumidity, 1) + '٪';
    hEl.classList.remove('err');
    dEl.textContent = faFixed(s.hallDewPoint, 1) + '°';
    dEl.classList.remove('err');
  } else {
    tEl.textContent = 'قطع سنسور'; tEl.classList.add('err');
    hEl.textContent = 'قطع سنسور'; hEl.classList.add('err');
    dEl.textContent = '--';
  }

  if (s.chamberValid) {
    cEl.textContent = faFixed(s.chamberTemp, 1) + '°';
    cEl.classList.remove('err');
    if (chHumEl) chHumEl.textContent = 'رطوبت اتاقک: ' + faFixed(s.chamberHumidity, 0) + '٪';
  } else {
    cEl.textContent = 'متصل نیست';
    cEl.classList.add('err');
    if (chHumEl) chHumEl.textContent = 'رطوبت اتاقک: --';
  }

  const bLblEl = document.getElementById('sBedLabel');
  const bRngEl = document.getElementById('sBedRange');
  if (bLblEl && bRngEl) {
    if (!s.bedValid || !s.bedCount) {
      bLblEl.textContent = 'دمای فعلی بستر:';
      bRngEl.textContent = 'متصل نیست';
    } else if (s.bedCount === 1) {
      bLblEl.textContent = 'دمای فعلی بستر (۱ سنسور):';
      bRngEl.textContent = faFixed(s.bedMax, 1) + '°';
    } else {
      bLblEl.textContent = `دمای فعلی بستر (${faNum(s.bedCount)} سنسور - کمترین تا بیشترین):`;
      bRngEl.textContent = `${faFixed(s.bedMin, 1)}° تا ${faFixed(s.bedMax, 1)}°`;
    }
  }

  const probesEl = document.getElementById('sBedProbes');
  if (!s.bedCount || s.bedCount === 0) {
    probesEl.innerHTML = '<span class="probe-pill err">هیچ سنسور بستری متصل نیست</span>';
  } else {
    let html = '';
    for (let i = 0; i < s.bedCount; i++) {
      const val = s.bedTemps[i];
      const ok = val > -50;
      html += `<span class="probe-pill ${ok ? '' : 'err'}">بستر ${faNum(i + 1)}: ${ok ? faFixed(val, 1) + '°' : 'قطع'}</span>`;
    }
    probesEl.innerHTML = html;
  }

  const auxStrip = document.getElementById('auxHomeStrip');
  const auxPills = document.getElementById('auxHomePills');
  if (auxStrip && auxPills) {
    const auxCfg = st.auxConfig || {};
    const ins = auxCfg.inputs || [];
    const pills = [];
    if (Number(auxCfg.roomTempSource || 0) > 0) {
      const ok = !!s.auxRoomTempValid;
      const alm = !!(st.alerts && (st.alerts.auxRoomTemp || st.alerts.auxRoomSensorFail));
      pills.push(`<span class="probe-pill ${(ok && !alm) ? '' : 'err'}">دمای اتاق مجاور: ${ok ? faFixed(s.auxRoomTemp, 1) + '°' : 'قطع'}</span>`);
    }
    const trigArr = s.auxInputTriggered || [false, false, false];
    for (let i = 0; i < 3; i++) {
      if (ins[i] && ins[i].enabled && !(i === 2 && Number(auxCfg.roomTempSource || 0) === 2)) {
        const hit = !!trigArr[i];
        pills.push(`<span class="probe-pill ${hit ? 'err' : ''}">${escHtml(ins[i].name || ('ورودی ' + faNum(i + 1)))}: ${hit ? 'تحریک شد!' : 'عادی'}</span>`);
      }
    }
    auxStrip.classList.toggle('hidden', pills.length === 0);
    auxPills.innerHTML = pills.join('');
  }
}

// =====================================================================
// عملگرهای آکاردئونی (۸ کانال دقیقاً منطبق با جدول پایه‌ها)
// =====================================================================
const ACTUATORS_META = [
  { ch: 0, title: 'فن کولر' },
  { ch: 1, title: 'پمپ آب کولر' },
  { ch: 2, title: 'فن خروجی (هواکش)' },
  { ch: 3, title: 'شیر برقی رطوبت‌ساز' },
  { ch: 4, title: 'هیتر و دریچه بخاری' },
  { ch: 5, title: 'دریچه و فن هوای تازه' },
  { ch: 6, title: 'سرمایش کمکی' },
  { ch: 7, title: 'روشنایی سالن' }
];

function buildActuatorSkeleton() {
  const wrap = document.getElementById('actuatorsContainer');
  if (!wrap || wrap.children.length === ACTUATORS_META.length) return;
  wrap.innerHTML = ACTUATORS_META.map(item => `
    <div class="act-card" id="act-card-${item.ch}">
      <div class="act-head" onclick="toggleActAccordion(${item.ch})">
        <div class="act-top">
          <div class="act-title">
            <span class="dot" id="act-dot-${item.ch}"></span>
            <span>${item.title}</span>
          </div>
          <span class="act-mode-badge" id="act-badge-${item.ch}">--</span>
        </div>
        <div class="act-meta">
          <span id="act-summary-${item.ch}">در حال دریافت اطلاعات...</span>
          <span class="act-chev">▼</span>
        </div>
      </div>
      <div class="act-body" id="act-body-${item.ch}">
        <div class="tri-switch" id="act-tri-${item.ch}">
          <button type="button" class="tri-btn" onclick="setRelayMode(${item.ch}, 0, false, event)">خاموش</button>
          <button type="button" class="tri-btn" onclick="setRelayMode(${item.ch}, 1, false, event)">خودکار</button>
          <button type="button" class="tri-btn" onclick="setRelayMode(${item.ch}, 2, false, event)">روشن</button>
        </div>
        <div id="act-params-${item.ch}">${buildActuatorParamsHtml(item.ch)}</div>
      </div>
    </div>
  `).join('');
}

function buildActuatorParamsHtml(ch) {
  if (ch === 0) {
    return `
      <div class="switch-row">
        <span>فعال‌سازی کنترل خودکار دما</span>
        <input type="checkbox" id="cfg-enTemp" class="chk">
      </div>
      <div class="grid-2">
        <div class="field"><label>دمای روشن شدن سرمایش (°)</label><input type="number" step="0.1" id="cfg-coolOn"></div>
        <div class="field"><label>دمای خاموش شدن سرمایش (°)</label><input type="number" step="0.1" id="cfg-coolOff"></div>
      </div>
      <div class="switch-row">
        <span>گردش هوای دوره‌ای در آماده‌باش</span>
        <input type="checkbox" id="cfg-enCirc" class="chk">
      </div>
      <div class="grid-2">
        <div class="field"><label>زمان روشن گردش (دقیقه)</label><input type="number" id="cfg-circOnMin"></div>
        <div class="field"><label>زمان خاموش گردش (دقیقه)</label><input type="number" id="cfg-circOffMin"></div>
      </div>
      <button class="btn primary sm full" onclick="saveActuatorSection(0)">ذخیره تنظیمات فن کولر</button>
    `;
  }
  if (ch === 1) {
    return `
      <div class="switch-row"><span>روشن شدن پمپ در سرمایش</span><input type="checkbox" id="cfg-pCool" class="chk"></div>
      <div class="switch-row"><span>روشن شدن پمپ در گرمایش</span><input type="checkbox" id="cfg-pHeat" class="chk"></div>
      <div class="switch-row"><span>روشن شدن پمپ در گردش هوا</span><input type="checkbox" id="cfg-pCirc" class="chk"></div>
      <div class="grid-2 mt-8">
        <div class="field"><label>پیش‌خیس پوشال قبل از فن (ثانیه)</label><input type="number" id="cfg-pToFan"></div>
        <div class="field"><label>تاخیر خاموشی پمپ پس از فن (ثانیه)</label><input type="number" id="cfg-fanToP"></div>
      </div>
      <button class="btn primary sm full" onclick="saveActuatorSection(1)">ذخیره تنظیمات پمپ آب</button>
    `;
  }
  if (ch === 2) {
    return `
      <div class="switch-row"><span>تایمر دوره‌ای تخلیه هوا</span><input type="checkbox" id="cfg-enCo2" class="chk"></div>
      <div class="field">
        <label>نحوه عملکرد فن خروجی</label>
        <select id="cfg-exhMode">
          <option value="0">فقط تایمری دوره‌ای</option>
          <option value="1">فقط همگام با فن کولر</option>
          <option value="2">هر دو (تایمری و همگام با کولر)</option>
        </select>
      </div>
      <div class="grid-2">
        <div class="field"><label>مدت روشن دوره‌ای (دقیقه)</label><input type="number" id="cfg-ventOnMin"></div>
        <div class="field"><label>مدت خاموش دوره‌ای (دقیقه)</label><input type="number" id="cfg-ventOffMin"></div>
        <div class="field"><label>تاخیر استارت بعد از کولر (ثانیه)</label><input type="number" id="cfg-cToExh"></div>
        <div class="field"><label>تاخیر خاموشی بعد از کولر (دقیقه)</label><input type="number" id="cfg-exhOffMin"></div>
      </div>
      <div class="switch-row"><span>پالس ضدشبنم در رطوبت بحرانی</span><input type="checkbox" id="cfg-exhDehum" class="chk"></div>
      <div class="grid-2">
        <div class="field"><label>سقف بحرانی رطوبت (٪)</label><input type="number" step="0.5" id="cfg-humCrit"></div>
        <div class="field"><label>پالس تخلیه ضدشبنم (ثانیه)</label><input type="number" id="cfg-dehumSec"></div>
      </div>
      <button class="btn primary sm full" onclick="saveActuatorSection(2)">ذخیره تنظیمات فن خروجی</button>
    `;
  }
  if (ch === 3) {
    return `
      <div class="switch-row"><span>فعال‌سازی کنترل خودکار رطوبت</span><input type="checkbox" id="cfg-enHum" class="chk"></div>
      <div class="field">
        <label>حالت پاشش رطوبت‌ساز</label>
        <select id="cfg-mistMode">
          <option value="0">هوشمند بر اساس سنسور + زمان استراحت</option>
          <option value="1">فقط تایمری دوره‌ای</option>
        </select>
      </div>
      <div class="grid-2">
        <div class="field"><label>حد پایین شروع رطوبت (٪)</label><input type="number" step="0.5" id="cfg-humMin"></div>
        <div class="field"><label>حد بالای توقف رطوبت (٪)</label><input type="number" step="0.5" id="cfg-humMax"></div>
        <div class="field"><label>مدت پاشش — دقیقه</label><input type="number" min="0" id="cfg-mistOnMin"></div>
        <div class="field"><label>مدت پاشش — ثانیه</label><input type="number" min="0" max="59" id="cfg-mistOnSec"></div>
      </div>
      <div class="field"><label>زمان استراحت جذب رطوبت (دقیقه)</label><input type="number" id="cfg-mistWait"></div>
      <div class="switch-row"><span>قفل رطوبت‌ساز هنگام کار پمپ کولر</span><input type="checkbox" id="cfg-lockPump" class="chk"></div>
      <div class="switch-row"><span>قفل رطوبت‌ساز هنگام کار بخاری</span><input type="checkbox" id="cfg-lockHeat" class="chk"></div>
      <button class="btn primary sm full" onclick="saveActuatorSection(3)">ذخیره تنظیمات رطوبت‌ساز</button>
    `;
  }
  if (ch === 4) {
    return `
      <div class="sw-pills" id="servoSwPills">
        <span class="sw-pill" id="swMinPill">میکروسوئیچ بسته: آزاد</span>
        <span class="sw-pill" id="swMaxPill">میکروسوئیچ حداکثر: آزاد</span>
        <span class="sw-pill" id="servoPosPill">موقعیت تقریبی: ۰٪</span>
      </div>
      <div class="btn-row mb-8">
        <button class="btn outline sm" onclick="cmdServo('open')">بازکردن دستی (۱ ثانیه)</button>
        <button class="btn outline sm" onclick="cmdServo('close')">بستن دستی (۱ ثانیه)</button>
        <button class="btn danger sm" onclick="cmdServo('stop')">توقف فوری</button>
      </div>
      <div class="grid-2">
        <div class="field"><label>دمای روشن شدن گرمایش (°)</label><input type="number" step="0.1" id="cfg-heatOn"></div>
        <div class="field"><label>دمای خاموش شدن گرمایش (°)</label><input type="number" step="0.1" id="cfg-heatOff"></div>
        <div class="field"><label>حداقل اختلاف گرمای اتاقک (°)</label><input type="number" step="0.1" id="cfg-chDiff"></div>
        <div class="field"><label>اندازه هر پله بازشدن (٪)</label><input type="number" min="1" max="100" id="cfg-hStepPct"></div>
        <div class="field"><label>فاصله بین پله‌ها (ثانیه)</label><input type="number" id="cfg-hStepSec"></div>
        <div class="field"><label>تخلیه گرمای باقیمانده بخاری (دقیقه)</label><input type="number" id="cfg-purgeMin"></div>
      </div>
      <button class="btn primary sm full" onclick="saveActuatorSection(4)">ذخیره تنظیمات گرمایش و بخاری</button>
    `;
  }
  if (ch === 5) {
    return `
      <div class="switch-row"><span>همراهی با کارکرد کولر و بخاری</span><input type="checkbox" id="cfg-faFollow" class="chk"></div>
      <div class="field"><label>تاخیر بستن دریچه بعد از توقف کولر (دقیقه)</label><input type="number" id="cfg-faPostMin"></div>
      <button class="btn primary sm full" onclick="saveActuatorSection(5)">ذخیره تنظیمات هوای تازه</button>
    `;
  }
  if (ch === 6) {
    return `
      <div class="switch-row"><span>فعال‌سازی سرمایش کمکی در دمای بالا</span><input type="checkbox" id="cfg-auxEn" class="chk"></div>
      <div class="field"><label>اختلاف دمای مجاز بالاتر از سقف کولر (°)</label><input type="number" step="0.1" id="cfg-auxOff"></div>
      <button class="btn primary sm full" onclick="saveActuatorSection(6)">ذخیره تنظیمات سرمایش کمکی</button>
    `;
  }
  if (ch === 7) {
    return `
      <div class="switch-row"><span>فعال‌سازی زمان‌بندی خودکار روشنایی</span><input type="checkbox" id="cfg-lEn" class="chk"></div>
      <div class="grid-2">
        <div class="field"><label>ساعت روشن شدن</label><input type="number" min="0" max="23" id="cfg-lOnH"></div>
        <div class="field"><label>دقیقه روشن شدن</label><input type="number" min="0" max="59" id="cfg-lOnM"></div>
        <div class="field"><label>ساعت خاموش شدن</label><input type="number" min="0" max="23" id="cfg-lOffH"></div>
        <div class="field"><label>دقیقه خاموش شدن</label><input type="number" min="0" max="59" id="cfg-lOffM"></div>
      </div>
      <button class="btn primary sm full" onclick="saveActuatorSection(7)">ذخیره زمان‌بندی روشنایی</button>
    `;
  }
  return '';
}

function toggleActAccordion(ch) {
  const card = document.getElementById('act-card-' + ch);
  if (!card) return;
  if (openAccordions.has(ch)) {
    openAccordions.delete(ch);
    card.classList.remove('open');
  } else {
    openAccordions.add(ch);
    card.classList.add('open');
    if (latestStatus) fillActuatorInputs(ch, latestStatus.activeConfig);
  }
}

function updateActuatorsLive(st, isInitial) {
  const act = st.actuators;
  const cfg = st.activeConfig;
  for (let i = 0; i < ACTUATORS_META.length; i++) {
    const ch = ACTUATORS_META[i].ch;
    const mode = act.modes[ch];   // 0=خاموش دستی, 1=خودکار, 2=روشن دستی
    const isOn = act.states[ch] === 1;

    const card = document.getElementById('act-card-' + ch);
    const dot = document.getElementById('act-dot-' + ch);
    const badge = document.getElementById('act-badge-' + ch);
    const sumEl = document.getElementById('act-summary-' + ch);
    const tri = document.getElementById('act-tri-' + ch);
    if (!card) continue;

    card.classList.toggle('is-on', isOn);
    card.classList.toggle('is-manual', mode !== 1);

    dot.className = 'dot ' + (isOn ? (mode === 1 ? 'on' : 'man-on') : '');

    if (mode === 1) {
      badge.textContent = isOn ? 'خودکار (روشن)' : 'خودکار (خاموش)';
      badge.className = 'act-mode-badge ' + (isOn ? 'auto-on' : 'auto-off');
    } else if (mode === 2) {
      badge.textContent = 'دستی (روشن)';
      badge.className = 'act-mode-badge man-on';
    } else {
      badge.textContent = 'دستی (خاموش)';
      badge.className = 'act-mode-badge man-off';
    }

    const btns = tri.querySelectorAll('.tri-btn');
    btns[0].className = 'tri-btn' + (mode === 0 ? ' active-off' : '');
    btns[1].className = 'tri-btn' + (mode === 1 ? ' active-auto' : '');
    btns[2].className = 'tri-btn' + (mode === 2 ? ' active-on' : '');

    sumEl.textContent = buildActuatorSummaryLine(ch, cfg, act);

    if (ch === 4) {
      const pMin = document.getElementById('swMinPill');
      const pMax = document.getElementById('swMaxPill');
      const pPos = document.getElementById('servoPosPill');
      if (pMin) {
        pMin.textContent = 'میکروسوئیچ بسته: ' + (act.swMinHit ? 'درگیر' : 'آزاد');
        pMin.className = 'sw-pill' + (act.swMinHit ? ' hit' : '');
      }
      if (pMax) {
        pMax.textContent = 'میکروسوئیچ حداکثر: ' + (act.swMaxHit ? 'درگیر' : 'آزاد');
        pMax.className = 'sw-pill' + (act.swMaxHit ? ' hit' : '');
      }
      if (pPos) {
        pPos.textContent = 'موقعیت تقریبی: ' + faNum(act.servoEstimatedPos) + '٪';
      }
    }

    if (isInitial) {
      fillActuatorInputs(ch, cfg);
    }
  }
}

function buildActuatorSummaryLine(ch, cfg, act) {
  if (ch === 0) {
    if (!cfg.enableTempControl) return 'کنترل دمای خودکار غیرفعال است';
    const coolOff = (cfg.tempMax - cfg.tempHysteresis).toFixed(1);
    return `روشن در ${faFixed(cfg.tempMax, 1)}° | خاموش در ${faNum(coolOff)}°`;
  }
  if (ch === 1) {
    return `سرمایش: ${cfg.pumpInCool ? 'بله' : 'خیر'} | گرمایش: ${cfg.pumpInHeat ? 'بله' : 'خیر'} | چرخش: ${cfg.pumpInCirc ? 'بله' : 'خیر'}`;
  }
  if (ch === 2) {
    const modeTxt = cfg.exhaustMode === 0 ? 'تایمری' : (cfg.exhaustMode === 1 ? 'همگام کولر' : 'هر دو');
    return `${modeTxt} | ${faNum(Math.round(cfg.cycleVentOnSec / 60))} دق روشن / ${faNum(Math.round(cfg.cycleVentOffSec / 60))} دق خاموش`;
  }
  if (ch === 3) {
    const m = Math.floor(cfg.mistPulseOnSec / 60);
    const s = cfg.mistPulseOnSec % 60;
    return `کمینه ${faFixed(cfg.humidityMin, 0)}٪ | بیشینه ${faFixed(cfg.humidityMax, 0)}٪ | پاشش ${faNum(m)} دق و ${faNum(s)} ثا`;
  }
  if (ch === 4) {
    const heatOff = (cfg.tempMin + (cfg.heatHysteresis || cfg.tempHysteresis)).toFixed(1);
    return `روشن در ${faFixed(cfg.tempMin, 1)}° | خاموش در ${faNum(heatOff)}° | دریچه ${faNum(act.servoEstimatedPos)}٪`;
  }
  if (ch === 5) {
    return (cfg.freshAirFollowCooler ? 'همراه کولر و بخاری' : 'غیرفعال') +
      ` | تاخیر ${faNum(Math.round(cfg.freshAirPostDelaySec / 60))} دقیقه`;
  }
  if (ch === 6) {
    return cfg.auxCoolEnable
      ? `فعال با اختلاف +${faFixed(cfg.auxCoolTempOffset, 1)}° بالاتر از سقف`
      : 'سرمایش کمکی غیرفعال است';
  }
  if (ch === 7) {
    return cfg.lightTimerEnable
      ? `روشن ${faNum(pad2(cfg.lightOnHour))}:${faNum(pad2(cfg.lightOnMin))} تا ${faNum(pad2(cfg.lightOffHour))}:${faNum(pad2(cfg.lightOffMin))}`
      : 'زمان‌بندی روشنایی غیرفعال';
  }
  return '';
}

function fillActuatorInputs(ch, cfg) {
  const setVal = (id, v) => { const el = document.getElementById(id); if (el) el.value = v; };
  const setChk = (id, v) => { const el = document.getElementById(id); if (el) el.checked = !!v; };

  if (ch === 0) {
    setChk('cfg-enTemp', cfg.enableTempControl);
    setVal('cfg-coolOn', cfg.tempMax.toFixed(1));
    setVal('cfg-coolOff', (cfg.tempMax - cfg.tempHysteresis).toFixed(1));
    setChk('cfg-enCirc', cfg.enableCirculationControl);
    setVal('cfg-circOnMin', Math.round(cfg.cycleCircOnSec / 60));
    setVal('cfg-circOffMin', Math.round(cfg.cycleCircOffSec / 60));
  } else if (ch === 1) {
    setChk('cfg-pCool', cfg.pumpInCool);
    setChk('cfg-pHeat', cfg.pumpInHeat);
    setChk('cfg-pCirc', cfg.pumpInCirc);
    setVal('cfg-pToFan', cfg.pumpToFanOnDelaySec);
    setVal('cfg-fanToP', cfg.fanToPumpOffDelaySec);
  } else if (ch === 2) {
    setChk('cfg-enCo2', cfg.enableCO2VentControl);
    setVal('cfg-exhMode', cfg.exhaustMode);
    setVal('cfg-ventOnMin', Math.round(cfg.cycleVentOnSec / 60));
    setVal('cfg-ventOffMin', Math.round(cfg.cycleVentOffSec / 60));
    setVal('cfg-cToExh', cfg.coolerToExhOnDelaySec);
    setVal('cfg-exhOffMin', Math.round(cfg.exhOffDelaySec / 60));
    setChk('cfg-exhDehum', cfg.exhDehumEnable);
    setVal('cfg-humCrit', cfg.humidityMaxCritical.toFixed(1));
    setVal('cfg-dehumSec', cfg.exhDehumPulseSec);
  } else if (ch === 3) {
    setChk('cfg-enHum', cfg.enableHumidityControl);
    setVal('cfg-mistMode', cfg.mistMode);
    setVal('cfg-humMin', cfg.humidityMin.toFixed(1));
    setVal('cfg-humMax', cfg.humidityMax.toFixed(1));
    setVal('cfg-mistOnMin', Math.floor(cfg.mistPulseOnSec / 60));
    setVal('cfg-mistOnSec', cfg.mistPulseOnSec % 60);
    setVal('cfg-mistWait', cfg.mistPulseWaitMin);
    setChk('cfg-lockPump', cfg.mistLockWithPump);
    setChk('cfg-lockHeat', cfg.mistLockWithHeat);
  } else if (ch === 4) {
    const hHyst = cfg.heatHysteresis > 0.05 ? cfg.heatHysteresis : cfg.tempHysteresis;
    setVal('cfg-heatOn', cfg.tempMin.toFixed(1));
    setVal('cfg-heatOff', (cfg.tempMin + hHyst).toFixed(1));
    setVal('cfg-chDiff', cfg.chamberDiffMin.toFixed(1));
    setVal('cfg-hStepPct', cfg.heatStepPercent);
    setVal('cfg-hStepSec', cfg.heatStepIntervalSec);
    setVal('cfg-purgeMin', Math.round(cfg.heaterPostPurgeSec / 60));
  } else if (ch === 5) {
    setChk('cfg-faFollow', cfg.freshAirFollowCooler);
    setVal('cfg-faPostMin', Math.round(cfg.freshAirPostDelaySec / 60));
  } else if (ch === 6) {
    setChk('cfg-auxEn', cfg.auxCoolEnable);
    setVal('cfg-auxOff', cfg.auxCoolTempOffset.toFixed(1));
  } else if (ch === 7) {
    setChk('cfg-lEn', cfg.lightTimerEnable);
    setVal('cfg-lOnH', cfg.lightOnHour);
    setVal('cfg-lOnM', cfg.lightOnMin);
    setVal('cfg-lOffH', cfg.lightOffHour);
    setVal('cfg-lOffM', cfg.lightOffMin);
  }
}

async function setRelayMode(ch, mode, confirmed, ev) {
  if (ev) ev.stopPropagation();
  try {
    const res = await apiCall('/api/cmd/relay', {
      method: 'POST',
      body: { ch, mode, confirmed: !!confirmed }
    });
    if (res && res.needsConfirm) {
      openModal(`
        <h3>هشدار بحرانی تغییر وضعیت عملگر</h3>
        <p>${escHtml(res.message || 'آیا از اعمال این تغییر اضطراری اطمینان دارید؟')}</p>
        <div class="btn-row">
          <button type="button" class="btn danger" onclick="confirmForceRelay(${ch}, ${mode})">تأیید و اجرای اجباری</button>
          <button type="button" class="btn ghost" onclick="closeModal()">انصراف</button>
        </div>
      `);
      return;
    }
    showToast((res && res.message) || 'تغییر وضعیت انجام شد.', (res && res.ok) ? 'ok' : 'err');
    refreshStatus(false);
  } catch (e) {
    showToast((e && e.message) || 'خطا در ارسال فرمان', 'err');
  }
}

function confirmForceRelay(ch, mode) {
  closeModal();
  setRelayMode(ch, mode, true);
}

async function cmdServo(action, confirmed = false) {
  try {
    const res = await apiCall('/api/cmd/servo', {
      method: 'POST',
      body: { action, ms: 1000, confirmed: !!confirmed }
    });
    if (res && res.needsConfirm) {
      openModal(`
        <h3>تأیید حرکت دستی دریچه بخاری</h3>
        <p>${escHtml(res.message || 'آیا از اعمال فرمان دستی دریچه بخاری اطمینان دارید؟')}</p>
        <div class="btn-row">
          <button type="button" class="btn danger" onclick="confirmForceServo('${escHtml(action)}')">تأیید و اجرا</button>
          <button type="button" class="btn ghost" onclick="closeModal()">انصراف</button>
        </div>
      `);
      return;
    }
    showToast((res && res.message) || 'فرمان دریچه ارسال شد.', (res && res.ok) ? 'ok' : 'err');
    refreshStatus(false);
  } catch (e) {
    showToast((e && e.message) || 'خطا در فرمان سروو', 'err');
  }
}

function confirmForceServo(action) {
  closeModal();
  cmdServo(action, true);
}

async function saveActuatorSection(ch) {
  const num = id => parseFloat(enDigits(document.getElementById(id).value));
  const intV = id => parseInt(enDigits(document.getElementById(id).value), 10);
  const chk = id => !!document.getElementById(id).checked;
  const okNum = (...vals) => vals.every(v => typeof v === 'number' && !Number.isNaN(v) && Number.isFinite(v));
  let patch = {};

  if (ch === 0) {
    const coolOn = num('cfg-coolOn');
    const coolOff = num('cfg-coolOff');
    if (!okNum(coolOn, coolOff) || coolOn <= coolOff) {
      return showToast('دمای روشن شدن سرمایش باید معتبر و بیشتر از دمای خاموش شدن باشد.', 'err');
    }
    const circOnV = intV('cfg-circOnMin');
    const circOffV = intV('cfg-circOffMin');
    const curAc = (latestStatus && latestStatus.activeConfig) || {};
    patch = {
      enableTempControl: chk('cfg-enTemp'),
      tempMax: coolOn,
      tempHysteresis: +(coolOn - coolOff).toFixed(1),
      enableCirculationControl: chk('cfg-enCirc'),
      cycleCircOnSec: okNum(circOnV) ? Math.max(60, circOnV * 60) : (curAc.cycleCircOnSec || 60),
      cycleCircOffSec: okNum(circOffV) ? Math.max(60, circOffV * 60) : (curAc.cycleCircOffSec || 300)
    };
  } else if (ch === 1) {
    const pToF = intV('cfg-pToFan'), fToP = intV('cfg-fanToP');
    if (!okNum(pToF, fToP)) return showToast('لطفاً زمان‌های پیش‌خیس و تاخیر پمپ را به‌صورت عددی وارد کنید.', 'err');
    patch = {
      pumpInCool: chk('cfg-pCool'),
      pumpInHeat: chk('cfg-pHeat'),
      pumpInCirc: chk('cfg-pCirc'),
      pumpToFanOnDelaySec: Math.max(0, pToF),
      fanToPumpOffDelaySec: Math.max(0, fToP)
    };
  } else if (ch === 2) {
    const exhM = intV('cfg-exhMode'), vOn = intV('cfg-ventOnMin'), vOff = intV('cfg-ventOffMin');
    const cToE = intV('cfg-cToExh'), eOff = intV('cfg-exhOffMin'), hCrit = num('cfg-humCrit'), dSec = intV('cfg-dehumSec');
    if (!okNum(exhM, vOn, vOff, cToE, eOff, hCrit, dSec)) {
      return showToast('لطفاً تمام مقادیر عددی فن خروجی را به‌درستی وارد کنید.', 'err');
    }
    patch = {
      enableCO2VentControl: chk('cfg-enCo2'),
      exhaustMode: exhM,
      cycleVentOnSec: Math.max(60, vOn * 60),
      cycleVentOffSec: Math.max(60, vOff * 60),
      coolerToExhOnDelaySec: Math.max(0, cToE),
      exhOffDelaySec: Math.max(0, eOff * 60),
      exhDehumEnable: chk('cfg-exhDehum'),
      humidityMaxCritical: hCrit,
      exhDehumPulseSec: Math.max(10, dSec)
    };
  } else if (ch === 3) {
    const hMin = num('cfg-humMin'), hMax = num('cfg-humMax');
    const mMin = intV('cfg-mistOnMin'), mSec = intV('cfg-mistOnSec'), mWait = intV('cfg-mistWait');
    if (!okNum(hMin, hMax) || hMin >= hMax) return showToast('حد پایین رطوبت باید معتبر و کمتر از حد بالا باشد.', 'err');
    if (!okNum(mMin, mSec, mWait)) return showToast('لطفاً مدت پاشش و زمان استراحت رطوبت‌ساز را صحیح وارد کنید.', 'err');
    const mOn = Math.max(0, mMin) * 60 + Math.max(0, mSec);
    patch = {
      enableHumidityControl: chk('cfg-enHum'),
      mistMode: intV('cfg-mistMode') || 0,
      humidityMin: hMin,
      humidityMax: hMax,
      mistPulseOnSec: Math.max(1, mOn),
      mistPulseWaitMin: Math.max(0, mWait),
      mistLockWithPump: chk('cfg-lockPump'),
      mistLockWithHeat: chk('cfg-lockHeat')
    };
  } else if (ch === 4) {
    const heatOn = num('cfg-heatOn');
    const heatOff = num('cfg-heatOff');
    const chDiff = num('cfg-chDiff'), hPct = intV('cfg-hStepPct'), hSec = intV('cfg-hStepSec'), purgeM = intV('cfg-purgeMin');
    if (!okNum(heatOn, heatOff) || heatOff <= heatOn) {
      return showToast('دمای خاموش شدن گرمایش باید معتبر و بیشتر از دمای روشن شدن آن باشد.', 'err');
    }
    if (!okNum(chDiff, hPct, hSec, purgeM)) return showToast('لطفاً تمام فیلدهای عددی گرمایش را صحیح وارد کنید.', 'err');
    patch = {
      tempMin: heatOn,
      heatHysteresis: +(heatOff - heatOn).toFixed(1),
      chamberDiffMin: chDiff,
      heatStepPercent: Math.min(100, Math.max(1, hPct)),
      heatStepIntervalSec: Math.max(5, hSec),
      heaterPostPurgeSec: Math.max(0, purgeM * 60)
    };
  } else if (ch === 5) {
    const faPost = intV('cfg-faPostMin');
    if (!okNum(faPost)) return showToast('لطفاً زمان تاخیر هوای تازه را وارد کنید.', 'err');
    patch = {
      freshAirFollowCooler: chk('cfg-faFollow'),
      freshAirPostDelaySec: Math.max(0, faPost * 60)
    };
  } else if (ch === 6) {
    const auxOff = num('cfg-auxOff');
    if (!okNum(auxOff)) return showToast('لطفاً اختلاف دمای سرمایش کمکی را صحیح وارد کنید.', 'err');
    patch = {
      auxCoolEnable: chk('cfg-auxEn'),
      auxCoolTempOffset: auxOff
    };
  } else if (ch === 7) {
    const onH = intV('cfg-lOnH'), onM = intV('cfg-lOnM'), offH = intV('cfg-lOffH'), offM = intV('cfg-lOffM');
    if (!okNum(onH, onM, offH, offM)) return showToast('لطفاً ساعت و دقیقه روشنایی را صحیح وارد کنید.', 'err');
    patch = {
      lightTimerEnable: chk('cfg-lEn'),
      lightOnHour: Math.min(23, Math.max(0, onH)),
      lightOnMin: Math.min(59, Math.max(0, onM)),
      lightOffHour: Math.min(23, Math.max(0, offH)),
      lightOffMin: Math.min(59, Math.max(0, offM))
    };
  }

  try {
    const res = await apiCall('/api/cmd/config', { method: 'POST', body: patch });
    if (res && res.ok && connMode === 'mqtt') {
      if (mqttCachedCfg.ac) Object.assign(mqttCachedCfg.ac, patch);
      else mqttCachedCfg.ac = Object.assign({}, (latestStatus && latestStatus.activeConfig) || {}, patch);
      if (latestStatus && latestStatus.activeConfig) {
        Object.assign(latestStatus.activeConfig, patch);
        updateActuatorsLive(latestStatus, true);
      }
    }
    showToast(res.message || 'تنظیمات با موفقیت ذخیره شد.', res.ok ? 'ok' : 'err');
    await refreshStatus(false);
    setTimeout(() => refreshStatus(false), 350);
  } catch (e) {
    showToast(e.message || 'خطا در ذخیره تنظیمات', 'err');
  }
}

// =====================================================================
// کمینه و بیشینه دما و رطوبت (۱، ۲، ۳ و ۷ روز)
// =====================================================================
function selectStatsRange(days, btn) {
  selectedStatsDays = days;
  document.querySelectorAll('#statsRangeBar .seg-btn').forEach(b => b.classList.remove('active'));
  if (btn) btn.classList.add('active');
  loadStatsExtremes(days);
}

async function loadStatsExtremes(days) {
  const box = document.getElementById('statsExtremesBox');
  if (!box) return;
  try {
    const d = await apiCall('/api/stats?days=' + days);
    if (!d.valid) {
      box.innerHTML = '<div class="muted full">هنوز آماری برای این بازه زمانی ثبت نشده است.</div>';
      return;
    }
    const bedValid = Boolean(d.bedMinTime && d.bedMinTime !== '--:--' && Number(d.bedMax) > -40);
    box.innerHTML = `
      <div class="ext-box"><span>کمینه دمای سالن (${faNum(d.tMinTime)})</span><strong>${faFixed(d.tMin, 1)}°</strong></div>
      <div class="ext-box"><span>بیشینه دمای سالن (${faNum(d.tMaxTime)})</span><strong>${faFixed(d.tMax, 1)}°</strong></div>
      <div class="ext-box"><span>کمینه رطوبت سالن (${faNum(d.hMinTime)})</span><strong>${faFixed(d.hMin, 0)}٪</strong></div>
      <div class="ext-box"><span>بیشینه رطوبت سالن (${faNum(d.hMaxTime)})</span><strong>${faFixed(d.hMax, 0)}٪</strong></div>
      <div class="ext-box"><span>کمینه دمای بستر (${bedValid ? faNum(d.bedMinTime) : '--:--'})</span><strong>${bedValid ? faFixed(d.bedMin, 1) + '°' : '--'}</strong></div>
      <div class="ext-box"><span>بیشینه دمای بستر (${bedValid ? faNum(d.bedMaxTime) : '--:--'})</span><strong>${bedValid ? faFixed(d.bedMax, 1) + '°' : '--'}</strong></div>
    `;
  } catch {
    box.innerHTML = '<div class="muted">خطا در خواندن آمار از کارت حافظه</div>';
  }
}

async function toggleVisitQuick() {
  if (!latestStatus) return;
  const target = !latestStatus.visitModeActive;
  try {
    const res = await apiCall('/api/cmd/visit', {
      method: 'POST',
      body: { enable: target, durationMin: latestStatus.activeConfig.visitModeDurationMin || 30 }
    });
    showToast(res.message || 'حالت بازدید تغییر یافت.', res.ok ? 'ok' : 'err');
    refreshStatus(false);
  } catch (e) {
    showToast(e.message || 'خطا', 'err');
  }
}

async function ackAlarms() {
  try {
    const res = await apiCall('/api/cmd/ack', { method: 'POST', body: {} });
    showToast(res.message || 'هشدار تأیید و ساکت شد.');
    refreshStatus(false);
  } catch {}
}

// =====================================================================
// تب ۲: مدیریت برنامه‌های کشت اختیاری (نام فارسی + فایل ایمن)
// =====================================================================
async function loadPrograms() {
  const box = document.getElementById('programsList');
  box.innerHTML = '<div class="muted">در حال دریافت فهرست برنامه‌ها...</div>';
  try {
    const data = await apiCall('/api/programs');
    const progs = data.programs || [];
    if (progs.length === 0) {
      box.innerHTML = '<div class="item-card muted">هنوز هیچ برنامه‌ای روی کارت حافظه ذخیره نشده است.</div>';
      return;
    }
    box.innerHTML = progs.map(p => {
      const isActive = (data.activeFileId && data.activeFileId === p.fileId);
      const coolOff = (p.tempMax - p.tempHysteresis).toFixed(1);
      const heatOff = (p.tempMin + (p.heatHysteresis || p.tempHysteresis)).toFixed(1);
      return `
        <div class="item-card ${isActive ? 'active-item' : ''}">
          <div class="item-head">
            <span class="item-title">${escHtml(p.displayName)}</span>
            ${isActive ? '<span class="badge badge-idle">برنامه فعال</span>' : ''}
          </div>
          <div class="item-meta">
            گرمایش: ${faFixed(p.tempMin, 1)}° تا ${faNum(heatOff)}° | سرمایش: ${faFixed(p.tempMax, 1)}° تا ${faNum(coolOff)}° | سقف بستر: ${faFixed(p.compostTempMax, 1)}° | رطوبت: ${faFixed(p.humidityMin, 0)}٪ تا ${faFixed(p.humidityMax, 0)}٪
          </div>
          <div class="btn-row">
            <button class="btn primary sm" onclick="runProgram('${escHtml(p.fileId)}')">اجرای برنامه</button>
            <button class="btn outline sm" onclick="previewProgram('${escHtml(p.fileId)}')">پیش‌نمایش</button>
            <button class="btn ghost sm" onclick="editProgram('${escHtml(p.fileId)}')">ویرایش</button>
            <button class="btn danger-outline sm" onclick="deleteProgram('${escHtml(p.fileId)}', '${escHtml(p.displayName)}')">حذف</button>
          </div>
        </div>
      `;
    }).join('');
  } catch (e) {
    box.innerHTML = '<div class="err-txt">خطا در دریافت برنامه‌ها از کارت حافظه</div>';
  }
}

async function saveNewProgram() {
  const name = document.getElementById('newProgName').value.trim();
  if (!name) return showToast('لطفاً یک نام فارسی برای برنامه وارد کنید.', 'err');
  const compEl = document.getElementById('newProgCompostMax');
  const compMax = compEl && compEl.value ? parseFloat(enDigits(compEl.value)) : null;
  try {
    const body = { displayName: name };
    if (compMax !== null && !Number.isNaN(compMax)) body.compostTempMax = compMax;
    const res = await apiCall('/api/programs/save', { method: 'POST', body });
    showToast(res.message || 'برنامه ذخیره شد.', res.ok ? 'ok' : 'err');
    if (res.ok) {
      document.getElementById('newProgName').value = '';
      loadPrograms();
      refreshStatus(false);
    }
  } catch (e) {
    showToast(e.message || 'خطا در ذخیره برنامه', 'err');
  }
}

async function clearActiveProgram() {
  try {
    const res = await apiCall('/api/programs/clear', { method: 'POST', body: {} });
    showToast(res.message || 'بازگشت به حالت دستی انجام شد.');
    loadPrograms();
    refreshStatus(false);
  } catch {}
}

async function runProgram(fileId) {
  try {
    const res = await apiCall('/api/programs/run', { method: 'POST', body: { fileId } });
    showToast(res.message || 'برنامه اجرا شد.', res.ok ? 'ok' : 'err');
    loadPrograms();
    refreshStatus(true);
  } catch (e) {
    showToast(e.message || 'خطا در اجرای برنامه', 'err');
  }
}

function deleteProgram(fileId, name) {
  openTwoStepDeleteModal({
    title: 'حذف برنامه کشت',
    step1Html: `آیا می‌خواهید برنامه «<strong>${escHtml(name)}</strong>» را از کارت حافظه حذف کنید؟`,
    step2Warn: `فایل تنظیمات برنامه «<strong>${escHtml(name)}</strong>» به‌طور دائمی از کارت حافظه پاک می‌شود و در صورت فعال بودن، کنترلر به حالت دستی بازمی‌گردد.`,
    confirmText: 'تأیید نهایی و حذف برنامه',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/programs/delete', { method: 'POST', body: { fileId } });
        showToast(res.message || 'برنامه حذف شد.', res.ok ? 'ok' : 'err');
        loadPrograms();
        refreshStatus(false);
      } catch {}
    }
  });
}

async function previewProgram(fileId) {
  try {
    const data = await apiCall('/api/programs/detail?id=' + encodeURIComponent(fileId));
    if (!data.ok) return showToast(data.message || 'برنامه یافت نشد', 'err');
    const c = data.config;
    const coolOff = (c.tempMax - c.tempHysteresis).toFixed(1);
    const heatOff = (c.tempMin + (c.heatHysteresis || c.tempHysteresis)).toFixed(1);
    openModal(`
      <h3>پیش‌نمایش برنامه: ${escHtml(c.programName || fileId)}</h3>
      <div class="item-meta">
        <p><strong>سرمایش:</strong> روشن در ${faFixed(c.tempMax, 1)}° — خاموش در ${faNum(coolOff)}°</p>
        <p><strong>گرمایش:</strong> روشن در ${faFixed(c.tempMin, 1)}° — خاموش در ${faNum(heatOff)}° (پله ${faNum(c.heatStepPercent)}٪ هر ${faNum(c.heatStepIntervalSec)} ثانیه)</p>
        <p><strong>سقف بحرانی دمای بستر:</strong> ${faFixed(c.compostTempMax, 1)}° | <strong>تخلیه گرمای باقیمانده بخاری:</strong> ${faNum(Math.round(c.heaterPostPurgeSec / 60))} دقیقه</p>
        <p><strong>رطوبت:</strong> از ${faFixed(c.humidityMin, 0)}٪ تا ${faFixed(c.humidityMax, 0)}٪ (بحرانی: ${faFixed(c.humidityMaxCritical, 0)}٪)</p>
        <p><strong>پاشش رطوبت‌ساز:</strong> ${faNum(Math.floor(c.mistPulseOnSec / 60))} دق و ${faNum(c.mistPulseOnSec % 60)} ثا — استراحت ${faNum(c.mistPulseWaitMin)} دقیقه</p>
        <p><strong>چرخه هواکش خروجی:</strong> ${faNum(Math.round(c.cycleVentOnSec / 60))} دق روشن / ${faNum(Math.round(c.cycleVentOffSec / 60))} دق خاموش</p>
        <p><strong>چرخه گردش هوا:</strong> ${faNum(Math.round(c.cycleCircOnSec / 60))} دق روشن / ${faNum(Math.round(c.cycleCircOffSec / 60))} دق خاموش</p>
      </div>
      <div class="btn-row">
        <button class="btn primary" onclick="closeModal();runProgram('${escHtml(fileId)}')">اجرای این برنامه</button>
        <button class="btn ghost" onclick="closeModal()">بستن</button>
      </div>
    `);
  } catch {
    showToast('خطا در خواندن جزئیات برنامه', 'err');
  }
}

async function editProgram(fileId) {
  try {
    const data = await apiCall('/api/programs/detail?id=' + encodeURIComponent(fileId));
    if (!data.ok) return showToast(data.message || 'برنامه یافت نشد', 'err');
    const c = data.config;
    const coolOff = (c.tempMax - c.tempHysteresis).toFixed(1);
    const heatOff = (c.tempMin + (c.heatHysteresis || c.tempHysteresis)).toFixed(1);
    openModal(`
      <h3>ویرایش برنامه: ${escHtml(c.programName || fileId)}</h3>
      <div class="field"><label>نام نمایشی فارسی برنامه</label><input type="text" id="ep-name" value="${escHtml(c.programName)}"></div>
      <div class="grid-2">
        <div class="field"><label>روشن سرمایش (°)</label><input type="number" step="0.1" id="ep-cOn" value="${c.tempMax.toFixed(1)}"></div>
        <div class="field"><label>خاموش سرمایش (°)</label><input type="number" step="0.1" id="ep-cOff" value="${coolOff}"></div>
        <div class="field"><label>روشن گرمایش (°)</label><input type="number" step="0.1" id="ep-hOn" value="${c.tempMin.toFixed(1)}"></div>
        <div class="field"><label>خاموش گرمایش (°)</label><input type="number" step="0.1" id="ep-hOff" value="${heatOff}"></div>
        <div class="field"><label>سقف بحرانی دمای بستر (°)</label><input type="number" step="0.5" id="ep-compMax" value="${c.compostTempMax.toFixed(1)}"></div>
        <div class="field"><label>استراحت جذب رطوبت (دقیقه)</label><input type="number" id="ep-mWait" value="${c.mistPulseWaitMin}"></div>
        <div class="field"><label>رطوبت کمینه (٪)</label><input type="number" step="0.5" id="ep-hMin" value="${c.humidityMin.toFixed(1)}"></div>
        <div class="field"><label>رطوبت بیشینه (٪)</label><input type="number" step="0.5" id="ep-hMax" value="${c.humidityMax.toFixed(1)}"></div>
        <div class="field"><label>هواکش روشن (دقیقه)</label><input type="number" id="ep-vOn" value="${Math.round(c.cycleVentOnSec / 60)}"></div>
        <div class="field"><label>هواکش خاموش (دقیقه)</label><input type="number" id="ep-vOff" value="${Math.round(c.cycleVentOffSec / 60)}"></div>
        <div class="field"><label>پاشش رطوبت (دقیقه)</label><input type="number" id="ep-mMin" value="${Math.floor(c.mistPulseOnSec / 60)}"></div>
        <div class="field"><label>پاشش رطوبت (ثانیه)</label><input type="number" max="59" id="ep-mSec" value="${c.mistPulseOnSec % 60}"></div>
      </div>
      <div class="btn-row">
        <button class="btn primary" onclick="submitProgramEdit('${escHtml(fileId)}', true)">ذخیره و اجرای برنامه</button>
        <button class="btn outline" onclick="submitProgramEdit('${escHtml(fileId)}', false)">فقط ذخیره در فایل</button>
        <button class="btn ghost" onclick="closeModal()">انصراف</button>
      </div>
    `);
  } catch {
    showToast('خطا در بارگذاری فرم ویرایش', 'err');
  }
}

async function submitProgramEdit(fileId, runNow = false) {
  const num = id => parseFloat(enDigits(document.getElementById(id).value));
  const intV = id => parseInt(enDigits(document.getElementById(id).value), 10);
  const okNum = (...vals) => vals.every(v => typeof v === 'number' && !Number.isNaN(v) && Number.isFinite(v));
  const cOn = num('ep-cOn'), cOff = num('ep-cOff');
  const hOn = num('ep-hOn'), hOff = num('ep-hOff');
  const compMax = num('ep-compMax'), hMin = num('ep-hMin'), hMax = num('ep-hMax');
  const vOn = intV('ep-vOn'), vOff = intV('ep-vOff'), mMin = intV('ep-mMin'), mSec = intV('ep-mSec'), mWait = intV('ep-mWait');
  if (!okNum(cOn, cOff, hOn, hOff) || cOn <= cOff || hOff <= hOn) {
    return showToast('محدوده دماهای روشن و خاموش معتبر نیست.', 'err');
  }
  if (!okNum(compMax, hMin, hMax, vOn, vOff, mMin, mSec, mWait) || hMin >= hMax) {
    return showToast('لطفاً تمام فیلدهای رطوبت و تایمرها را به‌درستی وارد کنید.', 'err');
  }
  const payload = {
    fileId,
    runNow: !!runNow,
    displayName: document.getElementById('ep-name').value.trim(),
    config: {
      tempMax: cOn,
      tempHysteresis: +(cOn - cOff).toFixed(1),
      tempMin: hOn,
      heatHysteresis: +(hOff - hOn).toFixed(1),
      compostTempMax: compMax,
      humidityMin: hMin,
      humidityMax: hMax,
      cycleVentOnSec: Math.max(60, vOn * 60),
      cycleVentOffSec: Math.max(60, vOff * 60),
      mistPulseOnSec: Math.max(1, Math.max(0, mMin) * 60 + Math.max(0, mSec)),
      mistPulseWaitMin: Math.max(0, mWait)
    }
  };
  try {
    const res = await apiCall('/api/programs/update', { method: 'POST', body: payload });
    showToast(res.message || 'تغییرات برنامه ذخیره شد.', res.ok ? 'ok' : 'err');
    closeModal();
    loadPrograms();
    refreshStatus(!!runNow);
  } catch {}
}

// =====================================================================
// تب ۳: بازه ثبت اطلاعات، دوره‌های کشت، نمودار آفلاین و بخش مالی
// =====================================================================
function renderLogIntervalBar(activeMin) {
  const vals = [1, 5, 10, 15, 30, 60];
  document.querySelectorAll('#logIntervalBar .seg-btn').forEach((btn, i) => {
    btn.classList.toggle('active', vals[i] === Number(activeMin));
  });
}

async function setLogInterval(m) {
  try {
    const res = await apiCall('/api/cmd/device', { method: 'POST', body: { logIntervalMin: m } });
    showToast(res.message || `بازه ثبت هر ${faNum(m)} دقیقه تنظیم شد.`);
    refreshStatus(false);
  } catch {}
}

function renderCycleControls() {
  const box = document.getElementById('cycleControlBox');
  if (!box || !latestStatus) return;
  if (latestStatus.hasActiveCycle) {
    const cid = latestStatus.activeCycleDate.replaceAll('/', '-');
    box.innerHTML = `
      <div class="switch-row">
        <span>دوره کشت فعال از تاریخ: <strong>${faNum(latestStatus.activeCycleDate)}</strong></span>
        <span class="badge badge-idle">در حال ثبت اطلاعات</span>
      </div>
      <div class="btn-row">
        <button class="btn outline sm" onclick="openCycleDetail('${escHtml(cid)}')">مدیریت و آمار مالی این دوره</button>
        <button class="btn danger sm" onclick="confirmEndCycle()">پایان دوره کشت فعلی</button>
      </div>
    `;
  } else {
    box.innerHTML = `
      <p class="muted">در حال حاضر هیچ دوره کشت فعالی باز نیست. برای شروع ثبت آمار روزانه، یک دوره جدید آغاز کنید.</p>
      <button class="btn primary full" onclick="openStartCycleModal()">شروع دوره کشت جدید</button>
    `;
  }
}

function onCyclePillClick() {
  switchTab(2, document.querySelectorAll('.nav-btn')[2]);
}

function openStartCycleModal() {
  const defDate = (latestStatus && latestStatus.sensors && latestStatus.sensors.jalaliDate) || '1405/09/05';
  openModal(`
    <h3>شروع دوره کشت جدید</h3>
    <p class="muted">تاریخ شروع دوره کشت را به صورت شمسی وارد کنید (پیش‌فرض تاریخ امروز دستگاه):</p>
    <div class="field">
      <label>تاریخ شمسی شروع دوره</label>
      <input type="text" id="startCycleDateInput" value="${escHtml(defDate)}" placeholder="مثلاً 1405/09/05">
    </div>
    <div class="btn-row">
      <button class="btn primary" onclick="submitStartCycle()">شروع و ایجاد پوشه دوره</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

async function submitStartCycle() {
  const raw = enDigits(document.getElementById('startCycleDateInput').value);
  if (!/^\d{4}\/\d{2}\/\d{2}$/.test(raw)) {
    return showToast('فرمت تاریخ باید مانند ۱۴۰۵/۰۹/۰۵ باشد.', 'err');
  }
  closeModal();
  try {
    const res = await apiCall('/api/cycles/start', { method: 'POST', body: { startDate: raw } });
    showToast(res.message || 'دوره کشت جدید آغاز شد.', res.ok ? 'ok' : 'err');
    await refreshStatus(false);
    loadCyclesList();
  } catch {}
}

function confirmEndCycle() {
  openModal(`
    <h3>پایان دوره کشت فعلی</h3>
    <p>آیا از بستن دوره کشت فعال مطمئن هستید؟ تمامی فایل‌ها و آمار مالی دوره روی کارت حافظه باقی می‌ماند.</p>
    <div class="btn-row">
      <button class="btn danger" onclick="executeEndCycle()">بله، دوره بسته شود</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

async function executeEndCycle() {
  closeModal();
  try {
    const res = await apiCall('/api/cycles/end', { method: 'POST', body: {} });
    showToast(res.message || 'دوره کشت بسته شد.', res.ok ? 'ok' : 'err');
    await refreshStatus(false);
    loadCyclesList();
  } catch {}
}

async function loadCyclesList() {
  const box = document.getElementById('cyclesList');
  if (!box) return;
  box.innerHTML = '<div class="muted">در حال دریافت فهرست دوره‌ها...</div>';
  try {
    const data = await apiCall('/api/cycles');
    const cycles = (data.cycles || []).slice().reverse();
    if (cycles.length === 0) {
      box.innerHTML = '<div class="item-card muted">هنوز هیچ دوره کشتی ثبت نشده است.</div>';
      return;
    }
    box.innerHTML = cycles.map(c => `
      <div class="item-card ${c.active ? 'active-item' : ''}" onclick="openCycleDetail('${escHtml(c.id)}')" style="cursor:pointer;">
        <div class="item-head">
          <span class="item-title">دوره کشت ${faNum(c.startDate)}</span>
          <span class="badge ${c.active ? 'badge-idle' : 'badge-circ'}">${c.active ? 'فعال' : 'بسته‌شده'}</span>
        </div>
        <div class="item-meta">
          تاریخ شروع: ${faNum(c.startDate)} ${c.endDate ? '| تاریخ پایان: ' + faNum(c.endDate) : ''}
        </div>
      </div>
    `).join('');
  } catch {
    box.innerHTML = '<div class="err-txt">خطا در خواندن فهرست دوره‌ها</div>';
  }
}

async function openCycleDetail(cycleId) {
  activeCycleDetailId = cycleId;
  document.getElementById('cyclesManagerArea').classList.add('hidden');
  const view = document.getElementById('cycleDetailView');
  view.classList.remove('hidden');
  view.innerHTML = '<div class="card muted">در حال بارگذاری اطلاعات دوره...</div>';

  try {
    const [detail, fin] = await Promise.all([
      apiCall('/api/cycles/detail?id=' + encodeURIComponent(cycleId)),
      apiCall('/api/finance?cycleId=' + encodeURIComponent(cycleId))
    ]);
    activeCycleDetailCache = detail;

    view.innerHTML = `
      <div class="card">
        <div class="item-head">
          <h3>جزئیات دوره ${faNum(detail.startDate)}</h3>
          <button class="btn ghost sm" onclick="closeCycleDetail()">بازگشت به فهرست</button>
        </div>
        <div class="item-meta">
          وضعیت: ${detail.active ? 'فعال' : 'بسته‌شده'} ${detail.endDate ? '| پایان: ' + faNum(detail.endDate) : ''}
        </div>
        <div class="btn-row">
          <button class="btn outline sm" onclick="jumpToJournal('${escHtml(cycleId)}')">مشاهده و ثبت یادداشت‌های این دوره</button>
          <button class="btn danger-outline sm" onclick="deleteWholeCycle('${escHtml(cycleId)}', '${escHtml(detail.startDate)}', ${detail.active ? 'true' : 'false'})">حذف کل دوره کشت</button>
        </div>
      </div>

      <div class="seg-bar">
        <button class="seg-btn ${activeCycleSubTab === 'stats' ? 'active' : ''}" onclick="switchCycleSubTab('${escHtml(cycleId)}', 'stats')">آمار و نمودار</button>
        <button class="seg-btn ${activeCycleSubTab === 'finance' ? 'active' : ''}" onclick="switchCycleSubTab('${escHtml(cycleId)}', 'finance')">برداشت و مالی</button>
        <button class="seg-btn ${activeCycleSubTab === 'files' ? 'active' : ''}" onclick="switchCycleSubTab('${escHtml(cycleId)}', 'files')">فایل‌های اکسل</button>
      </div>

      <div id="subTab-stats" class="${activeCycleSubTab === 'stats' ? '' : 'hidden'}">${renderStatsSubTab(detail)}</div>
      <div id="subTab-finance" class="${activeCycleSubTab === 'finance' ? '' : 'hidden'}">${renderFinanceSubTab(cycleId, fin)}</div>
      <div id="subTab-files" class="${activeCycleSubTab === 'files' ? '' : 'hidden'}">${renderFilesSubTab(cycleId, detail)}</div>
    `;
  } catch {
    view.innerHTML = '<div class="card err-txt">خطا در بارگذاری جزئیات دوره. <button class="btn ghost sm" onclick="closeCycleDetail()">بازگشت</button></div>';
  }
}

function closeCycleDetail() {
  activeCycleDetailId = '';
  activeCycleDetailCache = null;
  document.getElementById('cycleDetailView').classList.add('hidden');
  document.getElementById('cyclesManagerArea').classList.remove('hidden');
  loadCyclesList();
}

function switchCycleSubTab(cycleId, tab) {
  activeCycleSubTab = tab;
  openCycleDetail(cycleId);
}

function deleteWholeCycle(cycleId, startDate, isActive) {
  openTwoStepDeleteModal({
    title: 'حذف کامل دوره کشت',
    step1Html: `آیا می‌خواهید کل پوشه دوره کشت <strong>${faNum(startDate)}</strong> را از کارت حافظه حذف کنید؟`,
    step2Warn: `هشدار جدی: تمامی لاگ‌های دما و رطوبت، آمار روزانه، دفتر مالی و فروش و تمام یادداشت‌های دوره <strong>${faNum(startDate)}</strong> برای همیشه حذف می‌شوند${isActive ? ' (این دوره هم‌اکنون فعال است و ثبت اطلاعات آن متوقف خواهد شد)' : ''}.`,
    confirmText: 'حذف دائمی کل دوره',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/cycles/delete', { method: 'POST', body: { cycleId } });
        showToast(res.message || 'دوره حذف شد.', res.ok ? 'ok' : 'err');
        if (res.ok) {
          closeCycleDetail();
          await refreshStatus(false);
        }
      } catch {}
    }
  });
}

function toggleChartFilter(key) {
  chartFilterState[key] = !chartFilterState[key];
  const box = document.getElementById('subTab-stats');
  if (box && activeCycleDetailCache) {
    box.innerHTML = renderStatsSubTab(activeCycleDetailCache);
  }
}

function selectChartPoint(chartId, idx) {
  if (!activeCycleDetailCache || !activeCycleDetailCache.stats || !activeCycleDetailCache.stats[idx]) return;
  const r = activeCycleDetailCache.stats[idx];
  const tip = document.getElementById('chartTip-' + chartId);
  if (!tip) return;
  if (chartId === 'temp') {
    const parts = [];
    if (r.tMax !== null) parts.push(`بیشینه سالن: ${faFixed(r.tMax, 1)}° (${faNum(r.tMaxT || '--:--')})`);
    if (r.tMin !== null) parts.push(`کمینه سالن: ${faFixed(r.tMin, 1)}° (${faNum(r.tMinT || '--:--')})`);
    if (r.bedMax !== null) parts.push(`بیشینه بستر: ${faFixed(r.bedMax, 1)}° (${faNum(r.bedMaxT || '--:--')})`);
    if (r.bedMin !== null && r.bedMin !== undefined) parts.push(`کمترین بستر: ${faFixed(r.bedMin, 1)}° (${faNum(r.bedMinT || '--:--')})`);
    tip.textContent = `تاریخ ${faNum(r.date)} — ` + (parts.join(' | ') || 'بدون داده');
  } else {
    const parts = [];
    if (r.hMax !== null) parts.push(`بیشینه رطوبت: ${faFixed(r.hMax, 0)}٪ (${faNum(r.hMaxT || '--:--')})`);
    if (r.hMin !== null) parts.push(`کمینه رطوبت: ${faFixed(r.hMin, 0)}٪ (${faNum(r.hMinT || '--:--')})`);
    tip.textContent = `تاریخ ${faNum(r.date)} — ` + (parts.join(' | ') || 'بدون داده');
  }
}

function renderStatsSubTab(detail) {
  const stats = detail.stats || [];
  if (stats.length === 0) {
    return '<div class="card muted">هنوز آمار روزانه بسته‌شده‌ای برای این دوره ثبت نشده است (آمار روزانه پس از پایان روز یا اجرای ثبت نهایی ساخته می‌شود؛ فایل لحظه‌ای امروز در زیرتب «فایل‌های اکسل» قابل دانلود است).</div>';
  }
  const tempSeriesAll = [
    { key: 'tMax', color: '#dc2626', label: 'بیشینه دمای سالن' },
    { key: 'tMin', color: '#0284c7', label: 'کمینه دمای سالن' },
    { key: 'bedMax', color: '#d97706', label: 'بیشینه دمای بستر' },
    { key: 'bedMin', color: '#14b8a6', label: 'کمترین دمای بستر' }
  ];
  const humSeriesAll = [
    { key: 'hMax', color: '#0f766e', label: 'بیشینه رطوبت سالن' },
    { key: 'hMin', color: '#6366f1', label: 'کمینه رطوبت سالن' }
  ];
  const chartTemp = buildOfflineSvgChart('temp', stats, tempSeriesAll, '°');
  const chartHum = buildOfflineSvgChart('hum', stats, humSeriesAll, '٪');

  const rowsHtml = stats.map(r => `
    <tr>
      <td>${faNum(r.date)}</td>
      <td>${r.tMin !== null ? faFixed(r.tMin, 1) + '°' : '--'}</td>
      <td>${r.tMax !== null ? faFixed(r.tMax, 1) + '°' : '--'}</td>
      <td>${r.hMin !== null ? faFixed(r.hMin, 0) + '٪' : '--'}</td>
      <td>${r.hMax !== null ? faFixed(r.hMax, 0) + '٪' : '--'}</td>
      <td>${r.bedMin !== null && r.bedMin !== undefined ? faFixed(r.bedMin, 1) + '°' : '--'}</td>
      <td>${r.bedMax !== null ? faFixed(r.bedMax, 1) + '°' : '--'}</td>
    </tr>
  `).join('');

  return `
    <div class="card">
      <div class="card-head"><h3>نمودار روند دما و بستر</h3></div>
      ${chartTemp}
    </div>
    <div class="card">
      <div class="card-head"><h3>نمودار روند رطوبت</h3></div>
      ${chartHum}
    </div>
    <div class="card">
      <div class="card-head"><h3>جدول خلاصه آمار روزانه</h3></div>
      <div class="table-wrap">
        <table class="data-table">
          <thead><tr><th>تاریخ</th><th>کمینه دما</th><th>بیشینه دما</th><th>کمینه رطوبت</th><th>بیشینه رطوبت</th><th>کمترین بستر</th><th>بیشینه بستر</th></tr></thead>
          <tbody>${rowsHtml}</tbody>
        </table>
      </div>
    </div>
  `;
}

function buildOfflineSvgChart(chartId, stats, allSeries, unit) {
  const filterChips = allSeries.map(s => {
    const on = !!chartFilterState[s.key];
    return `<button type="button" class="flt-chip ${on ? 'on' : ''}" onclick="toggleChartFilter('${s.key}')"><span class="lg-dot" style="background:${s.color};opacity:${on ? 1 : 0.35}"></span><span>${on ? '✓ ' : ''}${s.label}</span></button>`;
  }).join('');

  const activeSeries = allSeries.filter(s => !!chartFilterState[s.key]);
  if (activeSeries.length === 0) {
    return `<div class="chart-filter-bar">${filterChips}</div><div class="muted">حداقل یک مورد را برای نمایش روی نمودار انتخاب کنید.</div>`;
  }

  const vals = [];
  stats.forEach(row => activeSeries.forEach(s => {
    if (row[s.key] !== null && row[s.key] !== undefined) vals.push(Number(row[s.key]));
  }));
  if (vals.length === 0) {
    return `<div class="chart-filter-bar">${filterChips}</div><div class="muted">داده معتبری برای رسم این موارد وجود ندارد.</div>`;
  }

  const dec = (unit === '°') ? 1 : 0;
  let minV = Math.floor(Math.min(...vals) - 1);
  let maxV = Math.ceil(Math.max(...vals) + 1);
  if (maxV <= minV) maxV = minV + 2;

  const n = stats.length;
  const padL = 44, padR = 38, padT = 26, padB = 34, h = 215, stepPx = 68;
  const svgW = Math.max(360, padL + padR + Math.max(n - 1, 0) * stepPx);
  const plotW = svgW - padL - padR;
  const plotH = h - padT - padB;
  const xAt = idx => n === 1 ? padL + plotW / 2 : padL + (idx * plotW) / (n - 1);
  const yAt = v => padT + plotH - ((v - minV) / (maxV - minV)) * plotH;

  let grid = '';
  for (let g = 0; g <= 4; g++) {
    const gy = padT + (g * plotH) / 4;
    const gv = maxV - (g * (maxV - minV)) / 4;
    grid += `<line x1="${padL}" y1="${gy.toFixed(1)}" x2="${svgW - padR}" y2="${gy.toFixed(1)}" stroke="#e2e8f0" stroke-width="1"/>`;
    grid += `<text x="${padL - 5}" y="${(gy + 3).toFixed(1)}" text-anchor="end" font-size="10" fill="#64748b">${faFixed(gv, dec)}${unit}</text>`;
  }

  let xAxisHtml = '';
  let hitZones = '';
  for (let i = 0; i < n; i++) {
    const gx = xAt(i);
    grid += `<line x1="${gx.toFixed(1)}" y1="${padT}" x2="${gx.toFixed(1)}" y2="${padT + plotH}" stroke="#eef2f6" stroke-dasharray="3,3" stroke-width="1"/>`;
    const shortDt = stats[i].date ? stats[i].date.slice(5) : '';
    xAxisHtml += `<text x="${gx.toFixed(1)}" y="${h - 10}" text-anchor="middle" font-size="10" font-weight="700" fill="#475569">${faNum(shortDt)}</text>`;
    hitZones += `<rect x="${(gx - 28).toFixed(1)}" y="0" width="56" height="${h}" fill="transparent" style="cursor:pointer" onclick="selectChartPoint('${chartId}', ${i})"/>`;
  }

  const slopeThr = (unit === '°') ? 1.5 : 5.0;
  const seriesDraw = activeSeries.map(s => {
    const pts = [];
    stats.forEach((row, idx) => {
      if (row[s.key] !== null && row[s.key] !== undefined) {
        const val = Number(row[s.key]);
        pts.push({ idx, val, x: xAt(idx), y: yAt(val) });
      }
    });
    if (pts.length === 0) return '';

    let minPt = pts[0], maxPt = pts[0];
    pts.forEach(p => {
      if (p.val < minPt.val) minPt = p;
      if (p.val > maxPt.val) maxPt = p;
    });

    const lineSvg = pts.length > 1
      ? `<polyline fill="none" stroke="${s.color}" stroke-width="2.2" points="${pts.map(p => `${p.x.toFixed(1)},${p.y.toFixed(1)}`).join(' ')}"/>`
      : '';

    const markersSvg = pts.map((p, k) => {
      const isMax = (p === maxPt);
      const isMin = (p === minPt && (pts.length === 1 || minPt !== maxPt));
      let isTurn = false;
      if (k > 0 && k < pts.length - 1) {
        const d1 = p.val - pts[k - 1].val;
        const d2 = pts[k + 1].val - p.val;
        isTurn = ((d1 > 0.1 && d2 < -0.1) || (d1 < -0.1 && d2 > 0.1) || Math.abs(d2 - d1) >= slopeThr);
      }

      let svg = `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="3.4" fill="${s.color}"/>`;
      if (isTurn && !isMax && !isMin) {
        svg = `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="5" fill="#fff" stroke="${s.color}" stroke-width="2"/>`;
      }
      if (isMax) {
        const lblY = Math.max(13, p.y - 9);
        svg = `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="6" fill="#fff" stroke="${s.color}" stroke-width="2.5"/>` +
              `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="2.8" fill="${s.color}"/>` +
              `<text x="${p.x.toFixed(1)}" y="${lblY.toFixed(1)}" text-anchor="middle" font-size="9.5" font-weight="800" fill="${s.color}">▲ ${faFixed(p.val, dec)}${unit}</text>`;
      } else if (isMin) {
        const lblY = Math.min(padT + plotH + 14, p.y + 15);
        svg = `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="6" fill="#fff" stroke="${s.color}" stroke-width="2.5"/>` +
              `<circle cx="${p.x.toFixed(1)}" cy="${p.y.toFixed(1)}" r="2.8" fill="${s.color}"/>` +
              `<text x="${p.x.toFixed(1)}" y="${lblY.toFixed(1)}" text-anchor="middle" font-size="9.5" font-weight="800" fill="${s.color}">▼ ${faFixed(p.val, dec)}${unit}</text>`;
      }
      return svg;
    }).join('');

    return lineSvg + markersSvg;
  }).join('');

  return `
    <div class="chart-filter-bar">${filterChips}</div>
    <div class="chart-scroll-hint">برای دیدن تمام روزها، نمودار را به چپ و راست بکشید و برای جزئیات دقیق روی هر روز لمس کنید (▲ بیشینه | ▼ کمینه | ○ نقاط شکست).</div>
    <div class="chart-box">
      <svg width="${svgW}" height="${h}" viewBox="0 0 ${svgW} ${h}" style="display:block;min-width:${svgW}px;">
        ${grid}${seriesDraw}${xAxisHtml}${hitZones}
      </svg>
    </div>
    <div id="chartTip-${chartId}" class="chart-tip">برای مشاهده جزئیات کامل و ساعت رخداد بیشینه/کمینه هر روز، روی ستون آن تاریخ بزنید.</div>
  `;
}

function recalcFinanceTotal(source) {
  const typeEl = document.getElementById('fin-type');
  const wEl = document.getElementById('fin-weight');
  const uEl = document.getElementById('fin-unit-price');
  const aEl = document.getElementById('fin-amount');
  const infoEl = document.getElementById('fin-live-calc');
  if (!typeEl || !aEl) return;

  const isHarvest = typeEl.value !== 'expense';
  const w = parseFloat(enDigits(wEl ? wEl.value : '0')) || 0;
  const u = parseInt(enDigits(uEl ? uEl.value : '0'), 10) || 0;

  if (isHarvest && (source === 'weight' || source === 'unit')) {
    if (w > 0 && u > 0) {
      aEl.value = String(Math.round(w * u));
    }
  }
  const tot = parseInt(enDigits(aEl.value || '0'), 10) || 0;
  if (infoEl) {
    if (isHarvest && w > 0 && tot > 0) {
      const avgUnit = u > 0 ? u : Math.round(tot / w);
      infoEl.textContent = `${faFixed(w, 1)} کیلوگرم × فی ${formatMoney(avgUnit)} ت = جمع ${formatMoney(tot)} تومان`;
    } else if (tot > 0) {
      infoEl.textContent = `مبلغ ثبتی: ${formatMoney(tot)} تومان`;
    } else {
      infoEl.textContent = '';
    }
  }
}

function renderFinanceSubTab(cycleId, fin) {
  const net = Number(fin.netProfit || 0);
  const rows = (fin.rows || []).slice().reverse();

  // تجمیع فروش روزانه (حتی با چند قیمت واحد مختلف در یک روز)
  const dailyMap = {};
  (fin.rows || []).forEach(r => {
    if (r.type !== 'expense') {
      if (!dailyMap[r.date]) dailyMap[r.date] = { date: r.date, count: 0, weightKg: 0, totalAmount: 0 };
      dailyMap[r.date].count++;
      dailyMap[r.date].weightKg += Number(r.weightKg || 0);
      dailyMap[r.date].totalAmount += Number(r.amount || 0);
    }
  });
  const dailyRows = Object.values(dailyMap).reverse();
  const dailyHtml = dailyRows.length === 0 ? '' : `
    <div class="card">
      <div class="card-head"><h3>خلاصه فروش روزانه</h3></div>
      <div class="table-wrap">
        <table class="data-table">
          <thead><tr><th>تاریخ</th><th>تعداد فروش</th><th>جمع وزن</th><th>میانگین فی هر کیلو</th><th>فروش کل آن روز</th></tr></thead>
          <tbody>
            ${dailyRows.map(d => {
              const avgP = d.weightKg > 0.001 ? Math.round(d.totalAmount / d.weightKg) : 0;
              return `<tr>
                <td>${faNum(d.date)}</td>
                <td>${faNum(d.count)} مورد</td>
                <td>${faFixed(d.weightKg, 1)} ک</td>
                <td>${formatMoney(avgP)} ت</td>
                <td><strong>${formatMoney(d.totalAmount)} تومان</strong></td>
              </tr>`;
            }).join('')}
          </tbody>
        </table>
      </div>
    </div>
  `;

  const rowsHtml = rows.length === 0
    ? '<div class="muted">هنوز مورد برداشت یا هزینه‌ای ثبت نشده است.</div>'
    : rows.map(r => {
        const unitP = Number(r.unitPrice || 0);
        const unitTxt = (r.type !== 'expense' && unitP > 0) ? ` | فی: ${formatMoney(unitP)} تومان/کیلو` : '';
        return `
          <div class="item-card">
            <div class="item-head">
              <span class="item-title">${r.type === 'expense' ? 'هزینه: ' : 'برداشت و فروش: '}${escHtml(r.title)}</span>
              <span class="badge ${r.type === 'expense' ? 'badge-heat' : 'badge-idle'}">${formatMoney(r.amount)} تومان</span>
            </div>
            <div class="item-meta">
              تاریخ: ${faNum(r.date)} ${r.type === 'harvest' ? '| وزن: ' + faFixed(r.weightKg, 1) + ' کیلوگرم' : ''}${unitTxt}
              ${r.note ? '<br>' + escHtml(r.note) : ''}
            </div>
            <div class="btn-row">
              <button class="btn danger-outline sm" onclick="deleteFinanceItem('${escHtml(cycleId)}', ${r.idx}, '${escHtml(r.title)}')">حذف ردیف</button>
            </div>
          </div>
        `;
      }).join('');

  return `
    <div class="finance-kpis">
      <div class="kpi-card pos"><span>جمع فروش و درآمد</span><strong>${formatMoney(fin.totalIncome)} ت</strong></div>
      <div class="kpi-card neg"><span>جمع هزینه‌ها</span><strong>${formatMoney(fin.totalExpense)} ت</strong></div>
      <div class="kpi-card ${net >= 0 ? 'pos' : 'neg'}"><span>سود یا زیان خالص</span><strong>${formatMoney(net)} ت</strong></div>
      <div class="kpi-card"><span>مجموع برداشت قارچ</span><strong>${faFixed(fin.totalWeightKg, 1)} کیلوگرم</strong></div>
    </div>

    ${dailyHtml}

    <div class="card">
      <div class="card-head"><h3>ثبت ردیف مالی جدید</h3></div>
      <div class="grid-2">
        <div class="field">
          <label>نوع عملیات</label>
          <select id="fin-type" onchange="document.getElementById('fin-harvest-row').classList.toggle('hidden', this.value==='expense'); recalcFinanceTotal('type');">
            <option value="harvest">برداشت و فروش قارچ</option>
            <option value="expense">هزینه (کمپوست، کارگر، انرژی...)</option>
          </select>
        </div>
        <div class="field"><label>عنوان</label><input type="text" id="fin-title" placeholder="مثلاً فروش فلش اول"></div>
      </div>
      <div class="grid-2" id="fin-harvest-row">
        <div class="field"><label>وزن برداشت (کیلوگرم)</label><input type="number" step="0.1" id="fin-weight" value="0" oninput="recalcFinanceTotal('weight')"></div>
        <div class="field"><label>قیمت هر کیلو (تومان)</label><input type="number" id="fin-unit-price" placeholder="مثلاً 310000" oninput="recalcFinanceTotal('unit')"></div>
      </div>
      <div class="field">
        <label>مبلغ کل (تومان) — محاسبه خودکار از وزن × قیمت واحد یا ورود دستی</label>
        <input type="number" id="fin-amount" placeholder="مثلاً 1550000" oninput="recalcFinanceTotal('amount')">
        <div id="fin-live-calc" class="fin-live-calc"></div>
      </div>
      <div class="field"><label>توضیحات اختیاری</label><input type="text" id="fin-note" placeholder="توضیح بیشتر..."></div>
      <button class="btn primary full" onclick="addFinanceItem('${escHtml(cycleId)}')">ثبت در دفتر دوره</button>
      ${rows.length > 0 ? `<button class="btn danger-outline full mt-8" onclick="clearFinanceLedger('${escHtml(cycleId)}')">حذف کامل دفتر مالی این دوره</button>` : ''}
    </div>

    <div class="stack-list">${rowsHtml}</div>
  `;
}

async function addFinanceItem(cycleId) {
  const type = document.getElementById('fin-type').value;
  const title = document.getElementById('fin-title').value.trim();
  const weightKg = parseFloat(enDigits(document.getElementById('fin-weight').value || '0')) || 0;
  const unitPrice = parseInt(enDigits(document.getElementById('fin-unit-price').value || '0'), 10) || 0;
  let amount = parseInt(enDigits(document.getElementById('fin-amount').value || '0'), 10);
  if (type !== 'expense' && (Number.isNaN(amount) || amount <= 0) && weightKg > 0 && unitPrice > 0) {
    amount = Math.round(weightKg * unitPrice);
  }
  const note = document.getElementById('fin-note').value.trim();

  if (!title || Number.isNaN(amount) || amount <= 0) {
    return showToast('عنوان، وزن/قیمت واحد یا مبلغ کل معتبر را وارد کنید.', 'err');
  }
  try {
    const res = await apiCall('/api/finance/add', {
      method: 'POST',
      body: { cycleId, type, title, weightKg, unitPrice: type === 'expense' ? 0 : unitPrice, amount, note }
    });
    showToast(res.message || 'ثبت شد.', res.ok ? 'ok' : 'err');
    if (res.ok) openCycleDetail(cycleId);
  } catch {}
}

function deleteFinanceItem(cycleId, idx, title) {
  openTwoStepDeleteModal({
    title: 'حذف ردیف مالی',
    step1Html: `آیا می‌خواهید ردیف مالی «<strong>${escHtml(title || '')}</strong>» را از دفتر دوره حذف کنید؟`,
    step2Warn: `ردیف «<strong>${escHtml(title || '')}</strong>» برای همیشه از فایل مالی دوره پاک می‌شود و جمع فروش و سود مجدداً محاسبه خواهد شد.`,
    confirmText: 'تأیید نهایی و حذف ردیف مالی',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/finance/delete', { method: 'POST', body: { cycleId, idx } });
        showToast(res.message || 'حذف شد.', res.ok ? 'ok' : 'err');
        openCycleDetail(cycleId);
      } catch {}
    }
  });
}

function clearFinanceLedger(cycleId) {
  openTwoStepDeleteModal({
    title: 'حذف کامل فایل مالی دوره',
    step1Html: `آیا می‌خواهید تمام ردیف‌های برداشت، فروش و هزینه دوره <strong>${faNum(cycleId.replaceAll('-', '/'))}</strong> را پاک کنید؟`,
    step2Warn: 'هشدار: کل فایل <strong>finance.csv</strong> این دوره به‌طور کامل حذف می‌شود و تمامی آمار فروش و هزینه‌ها صفر خواهد شد.',
    confirmText: 'پاک‌سازی دائمی فایل مالی',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/finance/clear', { method: 'POST', body: { cycleId } });
        showToast(res.message || 'فایل مالی پاک شد.', res.ok ? 'ok' : 'err');
        openCycleDetail(cycleId);
      } catch {}
    }
  });
}

function renderFilesSubTab(cycleId, detail) {
  const files = ['daily_stats.csv', 'finance.csv', 'journal.csv'].concat(detail.dailyFiles || []);
  return `
    <div class="card">
      <div class="card-head"><h3>دانلود فایل‌های جدولی دوره (سازگار با اکسل)</h3></div>
      <div class="stack-list">
        ${files.map(fn => `
          <div class="switch-row" style="border-bottom:1px solid var(--border);padding:8px 0;">
            <span>${escHtml(fileLabelFa(fn))}</span>
            <button class="btn outline sm" onclick="downloadCycleCsv('${escHtml(cycleId)}', '${escHtml(fn)}')">دانلود فایل</button>
          </div>
        `).join('')}
      </div>
    </div>
  `;
}

function fileLabelFa(fn) {
  if (fn === 'daily_stats.csv') return 'جدول خلاصه آمار روزانه دوره';
  if (fn === 'finance.csv') return 'دفتر گزارش برداشت و مالی دوره';
  if (fn === 'journal.csv') return 'دفترچه یادداشت‌های دوره';
  return 'لاگ جزئیات روزانه تاریخ ' + faNum(fn.replace('.csv', '').replaceAll('-', '/'));
}

async function downloadCycleCsv(cycleId, fn) {
  if (connMode === 'mqtt') {
    showToast('در حال دریافت فایل از کارت SD روی اینترنت...', 'ok');
    try {
      let off = 0, eof = false, total = 0;
      const parts = [];
      for (let guard = 0; guard < 250 && !eof; guard++) {
        const res = await apiCall(`/api/cycles/sd_chunk?id=${encodeURIComponent(cycleId)}&file=${encodeURIComponent(fn)}&off=${off}`, { timeoutMs: 14000 });
        if (!res || !res.ok) {
          return showToast((res && res.message) || 'خطا در دریافت فایل از SD', 'err');
        }
        parts.push(res.data || '');
        total = Number(res.total || 0);
        off = Number(res.next || off);
        eof = !!res.eof || off >= total || (res.data || '').length === 0;
      }
      const blob = new Blob(['\uFEFF', ...parts], { type: 'text/csv;charset=utf-8' });
      const bUrl = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = bUrl;
      a.download = `${cycleId.replaceAll('/', '-')}_${fn}`;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(bUrl), 1500);
      showToast('فایل اکسل دوره با موفقیت دانلود شد.', 'ok');
    } catch (e) {
      showToast((e && e.message) || 'خطا در دانلود فایل اکسل', 'err');
    }
    return;
  }
  let url = resolveDirectUrl(`/api/cycles/download?id=${encodeURIComponent(cycleId)}&file=${encodeURIComponent(fn)}`);
  if (authToken) url += '&token=' + encodeURIComponent(authToken);
  window.location.href = url;
}

// =====================================================================
// تب ۴: دفترچه یادداشت‌های روزانه
// =====================================================================
async function populateJournalCycleSelector() {
  const sel = document.getElementById('journalCycleSelect');
  try {
    const data = await apiCall('/api/cycles');
    const cycles = (data.cycles || []).slice().reverse();
    if (cycles.length === 0) {
      sel.innerHTML = '<option value="">هیچ دوره کشتی ثبت نشده است</option>';
      document.getElementById('journalList').innerHTML = '<div class="muted">برای ثبت یادداشت ابتدا در بخش گزارش‌ها یک دوره کشت شروع کنید.</div>';
      return;
    }
    const prev = sel.value;
    sel.innerHTML = cycles.map(c =>
      `<option value="${escHtml(c.id)}">دوره ${faNum(c.startDate)} ${c.active ? '(فعال)' : ''}</option>`
    ).join('');
    if (prev && cycles.some(c => c.id === prev)) sel.value = prev;
    loadJournalNotes();
  } catch {}
}

function jumpToJournal(cycleId) {
  switchTab(3, document.querySelectorAll('.nav-btn')[3]);
  setTimeout(() => {
    const sel = document.getElementById('journalCycleSelect');
    if (sel) { sel.value = cycleId; loadJournalNotes(); }
  }, 250);
}

async function loadJournalNotes() {
  const sel = document.getElementById('journalCycleSelect');
  const box = document.getElementById('journalList');
  const cid = sel.value;
  if (!cid) return;
  try {
    const data = await apiCall('/api/journal?cycleId=' + encodeURIComponent(cid));
    const rows = (data.rows || []).slice().reverse();
    if (rows.length === 0) {
      box.innerHTML = '<div class="item-card muted">هنوز یادداشتی برای این دوره ثبت نشده است.</div>';
      return;
    }
    box.innerHTML = rows.map(r => `
      <div class="item-card">
        <div class="item-head">
          <span class="badge badge-circ">${faNum(r.date)} — ساعت ${faNum(r.time)}</span>
          <button class="btn danger-outline sm" onclick="deleteJournalItem('${escHtml(cid)}', ${r.idx})">حذف</button>
        </div>
        <div class="mt-8">${escHtml(r.text)}</div>
      </div>
    `).join('');
  } catch {
    box.innerHTML = '<div class="err-txt">خطا در خواندن یادداشت‌ها</div>';
  }
}

async function addJournalNote() {
  const cid = document.getElementById('journalCycleSelect').value;
  const text = document.getElementById('journalText').value.trim();
  if (!cid) return showToast('ابتدا یک دوره کشت فعال داشته باشید.', 'err');
  if (!text) return showToast('متن یادداشت را بنویسید.', 'err');
  try {
    const res = await apiCall('/api/journal/add', { method: 'POST', body: { cycleId: cid, text } });
    showToast(res.message || 'یادداشت ثبت شد.', res.ok ? 'ok' : 'err');
    if (res.ok) {
      document.getElementById('journalText').value = '';
      loadJournalNotes();
    }
  } catch {}
}

function deleteJournalItem(cycleId, idx) {
  openTwoStepDeleteModal({
    title: 'حذف یادداشت روزانه',
    step1Html: 'آیا می‌خواهید این یادداشت را از دفترچه دوره حذف کنید؟',
    step2Warn: 'یادداشت انتخاب‌شده برای همیشه از فایل <strong>journal.csv</strong> دوره پاک خواهد شد.',
    confirmText: 'تأیید نهایی و حذف یادداشت',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/journal/delete', { method: 'POST', body: { cycleId, idx } });
        showToast(res.message || 'حذف شد.', res.ok ? 'ok' : 'err');
        loadJournalNotes();
      } catch {}
    }
  });
}

// =====================================================================
// تب ۵: امنیت، ساعت خودکار گوشی، کالیبراسیون، شبکه و بخش‌های کشویی
// =====================================================================
const EV_CAT_LABELS = {
  0: 'سیستم',
  1: 'اقلیم',
  2: 'عملگرها',
  3: 'پیامک و شبکه',
  4: 'هشدار'
};

function toggleSetAcc(id) {
  const el = document.getElementById(id);
  if (!el) return;
  const willOpen = !el.classList.contains('open');
  const scope = el.closest('.tab-page') || document;
  scope.querySelectorAll('.set-acc.open').forEach(node => node.classList.remove('open'));
  if (!willOpen) return;
  el.classList.add('open');
  if (id === 'acc-evlog') loadEventLogs();
  if (id === 'acc-wifi') loadWifiBank();
  if (connMode === 'mqtt' && id !== 'acc-evlog') loadDevConfigRemote(id === 'acc-wifi');
}

function toggleSubAcc(parentId, subId, onOpenCb) {
  const el = document.getElementById(subId);
  if (!el) return;
  const willOpen = !el.classList.contains('open');
  document.querySelectorAll(`#${parentId} .sub-acc.open`).forEach(node => node.classList.remove('open'));
  if (!willOpen) return;
  el.classList.add('open');
  if (typeof onOpenCb === 'function') onOpenCb();
}

function toggleWifiSubAcc(id) {
  toggleSubAcc('acc-wifi', id, () => {
    if (id === 'subacc-modem') loadWifiBank();
  });
}

function toggleSimSubAcc(id) {
  toggleSubAcc('acc-sim', id, () => {
    if (id === 'subacc-sim-inbox') loadSmsInboxThreads();
  });
}

function jalaliMonthDays(jy, jm) {
  if (jm <= 6) return 31;
  if (jm <= 11) return 30;
  return [1, 5, 9, 13, 17, 22, 26, 30].includes(jy % 33) ? 30 : 29;
}

function jalaliShiftDays(jSlash, deltaDays) {
  const m = /^(\d{4})[\/-](\d{1,2})[\/-](\d{1,2})$/.exec(enDigits((jSlash || '').trim()));
  if (!m) return '';
  let y = parseInt(m[1], 10), mo = parseInt(m[2], 10), d = parseInt(m[3], 10);
  let rem = deltaDays;
  while (rem < 0) {
    d--;
    if (d < 1) {
      mo--;
      if (mo < 1) { mo = 12; y--; }
      d = jalaliMonthDays(y, mo);
    }
    rem++;
  }
  while (rem > 0) {
    d++;
    if (d > jalaliMonthDays(y, mo)) {
      d = 1;
      mo++;
      if (mo > 12) { mo = 1; y++; }
    }
    rem--;
  }
  return `${y}/${String(mo).padStart(2, '0')}/${String(d).padStart(2, '0')}`;
}

function setEvLogFilter(cat, btn) {
  evLogCatFilter = cat;
  document.querySelectorAll('#evCatBar .seg-btn').forEach(b => b.classList.toggle('active', b === btn));
  const relRow = document.getElementById('evRelayFilterRow');
  if (relRow) {
    relRow.classList.toggle('hidden', cat !== 2);
    if (cat !== 2) {
      evLogChFilter = -1;
      relRow.querySelectorAll('.seg-btn').forEach((b, i) => b.classList.toggle('active', i === 0));
    }
  }
  loadEventLogs();
}

function setEvRelayFilter(ch, btn) {
  evLogChFilter = ch;
  document.querySelectorAll('#evRelayFilterRow .seg-btn').forEach(b => b.classList.toggle('active', b === btn));
  loadEventLogs();
}

function normalizeEvDateInput(id) {
  const el = document.getElementById(id);
  if (!el) return '';
  const raw = enDigits(el.value || '').trim().replace(/-/g, '/');
  el.value = raw;
  return raw;
}

function applyEvDateFilter() {
  evLogFrom = normalizeEvDateInput('evFromDate');
  evLogTo = normalizeEvDateInput('evToDate');
  if (evLogFrom && !/^\d{4}\/\d{2}\/\d{2}$/.test(evLogFrom)) {
    return showToast('فرمت «از تاریخ» باید شبیه 1405/09/01 باشد.', 'err');
  }
  if (evLogTo && !/^\d{4}\/\d{2}\/\d{2}$/.test(evLogTo)) {
    return showToast('فرمت «تا تاریخ» باید شبیه 1405/09/07 باشد.', 'err');
  }
  loadEventLogs(true);
}

function evPresetToday() {
  const today = (latestStatus && latestStatus.sensors && latestStatus.sensors.jalaliDate) || '';
  if (!/^\d{4}\/\d{2}\/\d{2}$/.test(enDigits(today))) {
    return showToast('تاریخ ساعت دستگاه هنوز خوانده نشده است.', 'err');
  }
  const t = enDigits(today);
  document.getElementById('evFromDate').value = t;
  document.getElementById('evToDate').value = t;
  evLogFrom = t;
  evLogTo = t;
  loadEventLogs(true);
}

function evPresetDays(days) {
  const today = (latestStatus && latestStatus.sensors && latestStatus.sensors.jalaliDate) || '';
  const t = enDigits(today);
  if (!/^\d{4}\/\d{2}\/\d{2}$/.test(t)) {
    return showToast('تاریخ ساعت دستگاه هنوز خوانده نشده است.', 'err');
  }
  const f = jalaliShiftDays(t, -(days - 1));
  document.getElementById('evFromDate').value = f;
  document.getElementById('evToDate').value = t;
  evLogFrom = f;
  evLogTo = t;
  loadEventLogs(true);
}

function resetEvDateFilter() {
  evLogFrom = '';
  evLogTo = '';
  const fEl = document.getElementById('evFromDate');
  const tEl = document.getElementById('evToDate');
  if (fEl) fEl.value = '';
  if (tEl) tEl.value = '';
  loadEventLogs(true);
}

async function loadEventLogs(showFeedback = false) {
  const box = document.getElementById('evLogsList');
  if (!box) return;
  try {
    const qs = new URLSearchParams();
    if (evLogCatFilter >= 0) qs.set('cat', String(evLogCatFilter));
    if (evLogChFilter >= 0) qs.set('ch', String(evLogChFilter));
    if (evLogFrom) qs.set('from', evLogFrom);
    if (evLogTo) qs.set('to', evLogTo);
    const res = await apiCall('/api/logs?' + qs.toString());
    if (!res || !res.ok || !Array.isArray(res.logs)) {
      box.innerHTML = '<p class="muted">دریافت گزارش رخدادها ناموفق بود.</p>';
      return;
    }
    const sub = document.getElementById('sub-evlog');
    if (sub) {
      if (res.source === 'sd') {
        sub.textContent = `تاریخچه کارت حافظه (/events.csv): نمایش ${faNum(res.logs.length)} از ${faNum(res.totalMatched || res.logs.length)} مورد`;
      } else {
        sub.textContent = `نمایش زنده (${faNum(res.logs.length)} رخداد اخیر) — ذخیره پیوسته در /events.csv`;
      }
    }
    if (!res.logs.length) {
      box.innerHTML = '<p class="muted">موردی برای نمایش با فیلتر انتخاب‌شده یافت نشد.</p>';
      return;
    }
    box.innerHTML = res.logs.map(ev => {
      const c = Number(ev.cat) || 0;
      const lbl = EV_CAT_LABELS[c] || 'سیستم';
      const dtStr = [ev.d ? faNum(ev.d) : '', ev.t ? faNum(ev.t) : ''].filter(Boolean).join(' — ');
      return `<div class="ev-row ev-cat-${c}">
        <div class="ev-meta">
          <span class="ev-badge">${escHtml(lbl)}</span>
          <span class="ev-time">${escHtml(dtStr || '--')}</span>
        </div>
        <div class="ev-msg">${escHtml(ev.msg || '')}</div>
      </div>`;
    }).join('');
    if (showFeedback) showToast('گزارش رخدادها بروزرسانی شد', 'ok');
  } catch {
    box.innerHTML = '<p class="muted">خطا در ارتباط با دستگاه برای دریافت رخدادها.</p>';
  }
}

function clearEventLogs() {
  openTwoStepDeleteModal({
    title: 'پاک‌سازی تاریخچه رخدادهای سیستم',
    step1Html: 'آیا می‌خواهید کل تاریخچه رخدادهای سیستم (حافظه زنده و فایل <strong>/events.csv</strong> روی کارت SD) را پاک کنید؟',
    step2Warn: 'تمامی لاگ‌های ثبت‌شده گذشته در فایل <strong>/events.csv</strong> برای همیشه حذف خواهند شد.',
    confirmText: 'تأیید نهایی و پاک‌سازی رخدادها',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/logs/clear', { method: 'POST' });
        showToast(res.message || 'تاریخچه رخدادها پاک شد.', res.ok ? 'ok' : 'err');
        resetEvDateFilter();
      } catch {}
    }
  });
}

function renderConnectedModemBox(st) {
  const credBox = document.getElementById('connectedModemCreds');
  if (!credBox || !st) return;
  const netModeNum = Number(st.wifiNetMode !== undefined ? st.wifiNetMode : 0);
  const showCreds = !!(st.wifiRadioOn && st.wifiStaConnected && (netModeNum === 0 || netModeNum === 2) && st.staSsid);
  credBox.classList.toggle('hidden', !showCreds);
  if (showCreds) {
    const pwText = st.staPass ? escHtml(st.staPass) : 'بدون رمز (شبکه باز)';
    credBox.innerHTML =
      `<div style="display:flex;justify-content:space-between;align-items:center;gap:8px;flex-wrap:wrap">` +
      `<span><b>مودم متصل:</b> <span dir="ltr" style="font-family:monospace">${escHtml(st.staSsid)}</span></span>` +
      `<span><b>رمز واردشده:</b> <span dir="ltr" style="font-family:monospace">${pwText}</span></span>` +
      `</div>`;
  } else {
    credBox.textContent = '';
  }
}

function updateSettingsSummaries(st) {
  const dc = st.deviceConfig || {};
  const s = st.sensors || {};
  const sim = st.sim || {};

  setTxt('sub-sec', dc.hasPassword ? 'رمز ورود فعال است' : 'ورود بدون رمز (آزاد)');
  setTxt('sub-rtc', `${faNum(s.jalaliDate || '--')} — ساعت ${faNum(s.timeString || '--:--')}`);
  const netModeNum = Number(st.wifiNetMode !== undefined ? st.wifiNetMode : 0);
  const netModeFa = netModeNum === 1 ? 'فقط مستقیم (هات‌اسپات)'
                  : (netModeNum === 2 ? 'فقط مودم سالن'
                  : (netModeNum === 3 ? 'خاموش کامل (وای‌فای خاموش)'
                  : 'خودکار (مودم + هات‌اسپات)'));
  const mq = st.mqtt || {};
  const mqShort = mq.enabled ? (mq.connected ? ' | اینترنت: متصل' : ' | اینترنت: در انتظار') : ' | اینترنت: خاموش';
  const radioShort = (netModeNum === 3 || !st.wifiRadioOn) ? 'خاموش' : 'روشن';
  setTxt('sub-wifi', `${radioShort} (${netModeFa})${mqShort}`);

  const netBox = document.getElementById('wifiDeviceNetInfo');
  if (netBox) {
    if (!isConnectedNow) {
      renderAppConnPrefBar();
    } else {
      const parts = [];
      parts.push(connMode === 'mqtt' ? 'اتصال: اینترنت' : 'اتصال: مستقیم');
      parts.push(`حالت برد: ${netModeFa}`);
      if (st.staIp) parts.push(`IP مودم: ${st.staIp}`);
      if (st.wifiApActive && netModeNum !== 2 && netModeNum !== 3 && st.wifiRadioOn) parts.push(`هات‌اسپات: ۱۹۲.۱۶۸.۴.۱`);
      if (st.macAddress) parts.push(`MAC: ${st.macAddress}`);
      netBox.textContent = parts.join(' | ');
    }
  }
  renderConnectedModemBox(st);
  if (connMode === 'mqtt' && !mqttDevLoadedOnce && st.wifiRadioOn && st.wifiStaConnected && (netModeNum === 0 || netModeNum === 2) && !st.staSsid) {
    const accWifi = document.getElementById('acc-wifi');
    if (accWifi && accWifi.classList.contains('open')) loadDevConfigRemote(false);
  }
  setTxt('sub-wifi-modem', dc.wifiSsid ? `شبکه فعلی: ${dc.wifiSsid}${st.wifiStaConnected ? ' (متصل)' : ''}` : 'تنظیم مودم و شبکه‌های ذخیره‌شده');
  setTxt('sub-wifi-adv', `${radioShort} (${netModeFa})${mq.enabled ? ' | اینترنت فعال' : ' | اینترنت خاموش'}`);

  const mqBox = document.getElementById('mqttConnSummary');
  if (mqBox) {
    mqBox.textContent = mq.statusText
      ? `وضعیت اتصال اینترنتی: ${mq.statusText}${mq.connected && mq.lastTxSec ? ' (ارسال ' + faNum(mq.lastTxSec) + ' ثا پیش)' : ''}`
      : 'وضعیت اتصال اینترنتی: غیرفعال';
  }
  setTxt('sub-oled', `تیک کلید: ${dc.buzzerKeyClick ? 'فعال' : 'خاموش'} | آژیر: ${dc.buzzerAlarm ? 'فعال' : 'خاموش'} | استندبای: ${dc.oledStandbyMin ? faNum(dc.oledStandbyMin) + ' دق' : 'همیشه روشن'}`);

  let simLbl = 'سیم‌کارت غیرفعال یا آفلاین';
  if (sim.netState === 3) simLbl = `متصل (${sim.operatorName || 'سیم‌کارت'}) — آنتن ${faNum(sim.signalBars)} از ۴`;
  else if (sim.netState === 2) simLbl = 'سیم‌کارت بدون آنتن شبکه';
  setTxt('sub-sim', simLbl);

  const auxCfg = st.auxConfig || {};
  const auxIns = auxCfg.inputs || [];
  const auxParts = [];
  const src = Number(auxCfg.roomTempSource || 0);
  if (src > 0) auxParts.push(s.auxRoomTempValid ? `دما: ${faFixed(s.auxRoomTemp, 1)}°` : 'دما: قطع');
  const enCnt = auxIns.filter((x, i) => x && x.enabled && !(i === 2 && src === 2)).length;
  if (enCnt > 0) auxParts.push(`${faNum(enCnt)} حسگر جانبی فعال`);
  setTxt('sub-aux', auxParts.length ? auxParts.join(' | ') : 'غیرفعال (قابل اتصال روی پایه‌های آزاد)');

  setTxt('sub-hw', `سقف بستر: ${faFixed(st.activeConfig.compostTempMax, 1)}° | اضطراری سالن: ${faFixed(dc.alarmHallTempMin ?? 10, 1)} تا ${faFixed(dc.alarmHallTempMax ?? 28, 1)}° | بازدید: ${faNum(st.activeConfig.visitModeDurationMin)} دق`);
}
function syncSettingsInputs(st) {
  const dc = st.deviceConfig;
  const ac = st.activeConfig;
  const s = st.sensors;

  document.getElementById('chkAutoSync').checked = !!dc.autoSyncTime;
  document.getElementById('rtcY').value = s.jYear || 1405;
  document.getElementById('rtcM').value = s.jMonth || 1;
  document.getElementById('rtcD').value = s.jDay || 1;
  document.getElementById('rtcH').value = s.hour || 0;
  document.getElementById('rtcMin').value = s.minute || 0;

  document.getElementById('setCompostMax').value = ac.compostTempMax.toFixed(1);
  document.getElementById('setVisitMin').value = ac.visitModeDurationMin || 30;
  document.getElementById('offHallT').value = dc.shtHallTempOffset.toFixed(1);
  document.getElementById('offHallH').value = dc.shtHallHumOffset.toFixed(1);
  document.getElementById('offChambT').value = dc.shtChamberTempOffset.toFixed(1);
  document.getElementById('offChambH').value = dc.shtChamberHumOffset.toFixed(1);
  document.getElementById('offB1').value = dc.ds18b20Offsets[0].toFixed(1);
  document.getElementById('offB2').value = dc.ds18b20Offsets[1].toFixed(1);
  document.getElementById('offB3').value = dc.ds18b20Offsets[2].toFixed(1);
  document.getElementById('setRelMinOn').value = dc.relayMinOnTimeSec;
  document.getElementById('setRelMinOff').value = dc.relayMinOffTimeSec;

  // وای‌فای و هات‌اسپات و اینترنت MQTT
  renderAppConnPrefBar();
  renderConnectedModemBox(st);
  const dirEl = document.getElementById('setDirectUrl');
  if (dirEl) dirEl.value = getDirectBaseUrl() || 'http://192.168.4.1';

  const nmEl = document.getElementById('setWifiNetMode');
  if (nmEl) nmEl.value = String(st.wifiNetMode !== undefined ? st.wifiNetMode : 0);
  const apIdleEl = document.getElementById('setApIdleOff');
  if (apIdleEl) apIdleEl.value = String(st.apIdleOffMin !== undefined ? st.apIdleOffMin : 10);
  document.getElementById('chkWifiAlwaysOn').checked = !!dc.wifiAlwaysOn;
  document.getElementById('setWifiAutoOff').value = String(dc.wifiAutoOffMin || 0);
  document.getElementById('setApSsid').value = dc.apSsid || 'Mushroom_Hall_Ctrl';
  document.getElementById('setWifiSsid').value = dc.wifiSsid || '';
  const activeModemSsid = st.staSsid || (st.wifiStaConnected ? (dc.wifiSsid || '') : '');
  renderWifiBankList(mqttWifiBank, activeModemSsid);
  const mq = st.mqtt || {};
  document.getElementById('chkMqttEn').checked = !!mq.enabled;
  document.getElementById('setMqttHost').value = mq.brokerHost || DEFAULT_MQTT_HOST;
  document.getElementById('setMqttPort').value = mq.brokerPort || DEFAULT_MQTT_PORT;
  document.getElementById('setMqttWsUrl').value = mq.wsUrl || DEFAULT_MQTT_WS_URL;
  document.getElementById('setMqttUser').value = mq.username || '';
  document.getElementById('setMqttPrefix').value = mq.topicPrefix || '';
  document.getElementById('setMqttWebCid').value = mq.webClientId || '';
  document.getElementById('setMqttDevId').value = mq.deviceId || '';
  document.getElementById('chkMqttExactCid').checked = (mq.exactClientId !== false);
  document.getElementById('setMqttPwaUrl').value = mq.pwaBaseUrl || DEFAULT_PWA_BASE_URL;
  document.getElementById('setMqttKeyHex').value = mq.aesKeyHex || '';
  const mqPassEl = document.getElementById('setMqttPass');
  if (mqPassEl) {
    mqPassEl.value = '';
    mqPassEl.placeholder = mq.hasPassword ? 'ذخیره شده (در صورت تغییر وارد کنید)' : 'رمز کارگزار';
  }

  // نمایشگر و بازر
  document.getElementById('chkBuzzClick').checked = !!dc.buzzerKeyClick;
  document.getElementById('chkBuzzAlarm').checked = !!dc.buzzerAlarm;
  document.getElementById('setOledAutoRet').value = String(dc.oledAutoReturnSec ?? 90);
  document.getElementById('setOledStandby').value = String(dc.oledStandbyMin ?? 5);
  document.getElementById('chkOledWakeAlm').checked = !!dc.oledWakeOnAlarm;
  document.getElementById('chkOledWakeRng').checked = !!dc.oledWakeOnOutOfRange;

  // سیم‌کارت و پیامک
  const nums = dc.smsAuthNumbers || ['', '', ''];
  document.getElementById('setSmsNum0').value = nums[0] || '';
  document.getElementById('setSmsNum1').value = nums[1] || '';
  document.getElementById('setSmsNum2').value = nums[2] || '';
  document.getElementById('setSmsPersian').value = dc.smsPersian ? '1' : '0';
  document.getElementById('chkSmsCompost').checked = !!dc.smsAlertCompost;
  document.getElementById('chkSmsSensor').checked = !!dc.smsAlertSensor;
  document.getElementById('chkSmsExtreme').checked = !!dc.smsAlertTempExtreme;
  document.getElementById('setAlarmTMin').value = (dc.alarmHallTempMin ?? 10).toFixed(1);
  document.getElementById('setAlarmTMax').value = (dc.alarmHallTempMax ?? 28).toFixed(1);
  document.getElementById('chkSmsPower').checked = !!dc.smsAlertPower;
  document.getElementById('chkSmsCall').checked = !!dc.smsVoiceCallEnable;
  document.getElementById('chkStopCallReject').checked = (!st.auxConfig || st.auxConfig.stopCallOnReject !== false);
  document.getElementById('setRetry1Min').value = dc.smsRetry1Min || 10;
  document.getElementById('setRetry2Min').value = dc.smsRetry2Min || 30;
  document.getElementById('setCallRedialMin').value = (st.auxConfig && st.auxConfig.callRedialMin != null) ? st.auxConfig.callRedialMin : 2;
  document.getElementById('setUssdCode').value = dc.simUssdCode || '*140*11#';

  // اتاق مجاور و حسگرهای جانبی
  const aux = st.auxConfig || {};
  document.getElementById('auxTempSource').value = String(aux.roomTempSource || 0);
  document.getElementById('auxTMin').value = (aux.roomTempMin ?? 5).toFixed(1);
  document.getElementById('auxTMax').value = (aux.roomTempMax ?? 40).toFixed(1);
  document.getElementById('auxTOff').value = (aux.roomTempOffset ?? 0).toFixed(1);
  document.getElementById('chkAuxTSms').checked = aux.roomTempAlertSms !== false;
  document.getElementById('chkAuxTCall').checked = !!aux.roomTempAlertCall;
  document.getElementById('chkAuxTBuz').checked = aux.roomTempAlertBuzzer !== false;
  document.getElementById('auxCooldownMin').value = aux.digitalCooldownMin || 5;
  const aIns = aux.inputs || [];
  for (let i = 0; i < 3; i++) {
    const it = aIns[i] || {};
    const enEl = document.getElementById('auxEn' + i);
    const nmEl = document.getElementById('auxName' + i);
    const ahEl = document.getElementById('auxActH' + i);
    const smEl = document.getElementById('auxSms' + i);
    const caEl = document.getElementById('auxCall' + i);
    const bzEl = document.getElementById('auxBuz' + i);
    if (enEl) enEl.checked = !!it.enabled;
    if (nmEl) nmEl.value = it.name || '';
    if (ahEl) ahEl.value = it.activeHigh ? '1' : '0';
    if (smEl) smEl.checked = it.alertSms !== false;
    if (caEl) caEl.checked = !!it.alertCall;
    if (bzEl) bzEl.checked = it.alertBuzzer !== false;
  }

  renderSystemHealth(st);
  renderAuxLiveStates(st);
  updateSettingsSummaries(st);
}

function renderSystemHealth(st) {
  const hw = st.hardware || {};
  const sim = st.sim || {};
  const simStBox = document.getElementById('smsStatusSummary');
  if (simStBox) {
    let netLbl = 'عدم شناسایی سیم‌کارت یا خاموشی ماژول';
    if (sim.netState === 3) netLbl = `متصل به شبکه ${sim.operatorName || ''} (قدرت آنتن: ${faNum(sim.signalBars)} از ۴)`;
    else if (sim.netState === 2) netLbl = 'سیم‌کارت موجود است ولی آنتن شبکه وجود ندارد';
    const guestInfo = sim.activeGuestCount > 0
      ? ` | مهمان فعال: ${faNum(sim.activeGuestNumber)} (${faNum(Math.ceil((sim.guestRemainingSec || 0) / 60))} دقیقه باقیمانده)`
      : '';
    simStBox.textContent = netLbl + guestInfo;
  }

  const ussdBox = document.getElementById('ussdResultBox');
  if (ussdBox) {
    if (sim.ussdPending) {
      ussdBox.textContent = 'در حال ارتباط با اپراتور و دریافت پاسخ اعتبار...';
    } else if (sim.lastUssdResult) {
      ussdBox.textContent = `پاسخ (${faNum(sim.lastUssdTime || '--:--')}): ${sim.lastUssdResult}`;
    }
  }

  const items = [
    { lbl: 'سنسور هوای سالن', ok: hw.shtHall },
    { lbl: 'سنسور اتاقک', ok: hw.shtChamber },
    { lbl: 'ساعت داخلی', ok: hw.rtc },
    { lbl: 'کارت حافظه', ok: hw.sdCard },
    { lbl: 'برد فرمان رله‌ها', ok: hw.pcf8574 },
    { lbl: 'سنسورهای بستر', ok: hw.bedSensors },
    { lbl: 'ماژول پیامک', ok: hw.sim800l },
    { lbl: 'برق شهر', ok: st.sensors.mainsPowerOk }
  ];
  const freeKb = Math.round((st.freeHeapBytes || 0) / 1024);
  const box = document.getElementById('sysHealthGrid');
  if (!box) return;
  const okCount = items.filter(it => it.ok).length;
  const subH = document.getElementById('sub-health');
  if (subH) subH.textContent = `${faNum(okCount)} از ${faNum(items.length)} بخش متصل | رم آزاد: ${faNum(freeKb)} کیلوبایت`;

  box.innerHTML = items.map(it => `
    <div class="health-box ${it.ok ? 'ok' : 'bad'}">
      <span>${it.lbl}</span>
      <strong>${it.ok ? 'متصل و سالم' : 'قطع / غیرفعال'}</strong>
    </div>
  `).join('') + `
    <div class="health-box ok">
      <span>حافظه آزاد پردازنده</span>
      <strong>${faNum(freeKb)} کیلوبایت</strong>
    </div>
    <div class="health-box ok">
      <span>نشانی شبکه دستگاه</span>
      <strong>${faNum(st.ipAddress || '۱۹۲.۱۶۸.۴.۱')}</strong>
    </div>
  `;
}

async function checkAutoPhoneTimeSync(st) {
  if (autoSyncAttempted || !st.deviceConfig.autoSyncTime) return;
  autoSyncAttempted = true;
  const d = new Date();
  const phoneLocalSec = Math.floor(Date.UTC(
    d.getFullYear(), d.getMonth(), d.getDate(),
    d.getHours(), d.getMinutes(), d.getSeconds()
  ) / 1000);
  const devSec = Number(st.sensors.epochTime || 0);
  if (Math.abs(phoneLocalSec - devSec) > 60) {
    await syncTimeWithPhone(false);
  }
}

async function syncTimeWithPhone(manual) {
  const d = new Date();
  try {
    const res = await apiCall('/api/rtc/set', {
      method: 'POST',
      body: {
        year: d.getFullYear(),
        month: d.getMonth() + 1,
        day: d.getDate(),
        hour: d.getHours(),
        minute: d.getMinutes(),
        second: d.getSeconds(),
        isJalali: false
      }
    });
    if (manual || res.ok) {
      showToast(manual ? (res.message || 'ساعت دستگاه با گوشی همگام شد.') : 'ساعت دستگاه خودکار با گوشی تنظیم شد.');
      refreshStatus(false);
    }
  } catch {}
}

async function saveAutoSyncToggle() {
  const en = !!document.getElementById('chkAutoSync').checked;
  try {
    const res = await apiCall('/api/cmd/device', { method: 'POST', body: { autoSyncTime: en } });
    showToast(res.message || 'تنظیم ذخیره شد.');
  } catch {}
}

async function saveManualRtc() {
  const intV = id => parseInt(enDigits(document.getElementById(id).value), 10);
  try {
    const res = await apiCall('/api/rtc/set', {
      method: 'POST',
      body: {
        year: intV('rtcY'),
        month: intV('rtcM'),
        day: intV('rtcD'),
        hour: intV('rtcH'),
        minute: intV('rtcMin'),
        second: 0,
        isJalali: true
      }
    });
    showToast(res.message || 'تاریخ و ساعت ثبت شد.', res.ok ? 'ok' : 'err');
    refreshStatus(false);
  } catch {}
}

async function savePasswordSetting() {
  const pw = enDigits(document.getElementById('setWebPass').value).trim();
  if (pw.length > 0 && !/^\d{4}$/.test(pw)) {
    return showToast('رمز یکپارچه وب‌اپ و نمایشگر باید دقیقاً ۴ رقم عددی (مثلاً 1234) یا خالی برای حذف قفل باشد.', 'err');
  }
  try {
    const res = await apiCall('/api/cmd/device', {
      method: 'POST',
      body: { setPassword: true, webPassword: pw }
    });
    showToast(res.message || 'رمز عبور به‌روزرسانی شد.', res.ok ? 'ok' : 'err');
    if (res.ok) {
      document.getElementById('setWebPass').value = '';
      authRequired = pw.length > 0;
      if (connMode === 'mqtt') {
        mqttPin = pw;
        mqttPinVerified = true;
        if (pw) ssSet('mh_mqtt_pin', pw);
        else ssDel('mh_mqtt_pin');
        loadDevConfigRemote(true);
      }
      document.getElementById('btnLogout').classList.toggle('hidden', !authRequired);
    }
  } catch {}
}

async function saveHardwareSettings() {
  const num = id => parseFloat(enDigits(document.getElementById(id).value || '0')) || 0;
  const intV = id => parseInt(enDigits(document.getElementById(id).value || '0'), 10) || 0;
  try {
    await apiCall('/api/cmd/config', {
      method: 'POST',
      body: {
        compostTempMax: num('setCompostMax'),
        visitModeDurationMin: Math.max(1, Math.min(240, intV('setVisitMin') || 30))
      }
    });
    const numDef = (id, defVal) => {
      const v = parseFloat(enDigits(document.getElementById(id).value));
      return Number.isFinite(v) ? v : defVal;
    };
    const devBody = {
      alarmHallTempMin: numDef('setAlarmTMin', 10),
      alarmHallTempMax: numDef('setAlarmTMax', 28),
      shtHallTempOffset: num('offHallT'),
      shtHallHumOffset: num('offHallH'),
      shtChamberTempOffset: num('offChambT'),
      shtChamberHumOffset: num('offChambH'),
      ds18b20Offsets: [num('offB1'), num('offB2'), num('offB3')],
      relayMinOnTimeSec: Math.max(0, intV('setRelMinOn')),
      relayMinOffTimeSec: Math.max(0, intV('setRelMinOff'))
    };
    const res = await apiCall('/api/cmd/device', { method: 'POST', body: devBody });
    if (res && res.ok !== false) applyLocalDevicePatch(devBody);
    showToast(res.message || 'تنظیمات سخت‌افزار ذخیره شد.', res.ok ? 'ok' : 'err');
    if (connMode === 'mqtt') loadDevConfigRemote(true);
    else refreshStatus(false);
  } catch {}
}

async function saveWifiModeSettings() {
  try {
    const nm = parseInt(document.getElementById('setWifiNetMode').value, 10);
    const apIdle = parseInt(document.getElementById('setApIdleOff').value, 10);
    if (connMode === 'mqtt' && (nm === 1 || nm === 3)) {
      if (!confirm('تغییر به حالت هات‌اسپات یا خاموش، اتصال مودم و ارتباط اینترنتی فعلی برد را قطع می‌کند. ادامه می‌دهید؟')) {
        return;
      }
    }
    const devModeBody = {
      wifiNetMode: Number.isNaN(nm) ? 0 : nm,
      apIdleOffMin: Number.isNaN(apIdle) ? 10 : apIdle,
      wifiAlwaysOn: !!document.getElementById('chkWifiAlwaysOn').checked,
      wifiAutoOffMin: parseInt(document.getElementById('setWifiAutoOff').value, 10) || 0
    };
    const res = await apiCall('/api/cmd/device', { method: 'POST', body: devModeBody });
    if (res && res.ok !== false) applyLocalDevicePatch(devModeBody);
    showToast(res.message || 'تنظیمات ارتباطی برد ذخیره شد.');
    if (connMode === 'mqtt') loadDevConfigRemote(true);
    else refreshStatus(false);
  } catch {}
}

async function toggleWifiRadioNow(enable) {
  if (connMode === 'mqtt' && !enable) {
    if (!confirm('خاموش کردن وای‌فای از راه دور باعث قطع کامل ارتباط اینترنتی دستگاه می‌شود و روشن کردن مجدد آن فقط از روی دکمه‌های پنل برد امکان‌پذیر است. ادامه می‌دهید؟')) {
      return;
    }
  }
  try {
    const res = await apiCall('/api/cmd/wifi', { method: 'POST', body: { enable: !!enable } });
    showToast(res.message || 'وضعیت رادیوی بی‌سیم تغییر کرد.');
    refreshStatus(false);
  } catch {}
}

async function saveHotspotSettings() {
  const apSsid = document.getElementById('setApSsid').value.trim();
  const apPass = document.getElementById('setApPass').value;
  if (!apSsid) return showToast('نام شبکه هات‌اسپات نمی‌تواند خالی باشد.', 'err');
  if (apPass.length > 0 && apPass.length < 8) {
    return showToast('رمز هات‌اسپات باید حداقل ۸ کاراکتر باشد.', 'err');
  }
  const body = { setHotspot: true, apSsid };
  if (apPass.length >= 8) body.apPass = apPass;
  try {
    const res = await apiCall('/api/cmd/device', { method: 'POST', body });
    if (res && res.ok !== false) {
      applyLocalDevicePatch(body);
      document.getElementById('setApPass').value = '';
    }
    showToast(res.message || 'تنظیمات هات‌اسپات ذخیره شد.', res.ok ? 'ok' : 'err');
    if (connMode === 'mqtt') loadDevConfigRemote(true);
    else refreshStatus(false);
  } catch {}
}

let _wifiScanTimer = null;
let _wifiTestTimer = null;

async function scanWifiNetworks() {
  const btn = document.getElementById('btnScanWifi');
  const box = document.getElementById('wifiScanResults');
  if (btn) { btn.disabled = true; btn.textContent = 'در حال جست‌وجوی شبکه‌های اطراف...'; }
  if (box) box.innerHTML = '<div class="muted">در حال اسکن شبکه‌های 2.4GHz... لطفاً چند ثانیه صبر کنید</div>';
  if (_wifiScanTimer) { clearTimeout(_wifiScanTimer); _wifiScanTimer = null; }
  try {
    await apiCall('/api/wifi/scan?start=1');
    pollWifiScanResults(0);
  } catch {
    if (btn) { btn.disabled = false; btn.textContent = 'جست‌وجوی شبکه‌های وای‌فای اطراف (2.4GHz)'; }
  }
}

async function pollWifiScanResults(attempt) {
  const btn = document.getElementById('btnScanWifi');
  const box = document.getElementById('wifiScanResults');
  try {
    const res = await apiCall('/api/wifi/scan');
    if (res && res.scanning && attempt < 15) {
      _wifiScanTimer = setTimeout(() => pollWifiScanResults(attempt + 1), 850);
      return;
    }
    if (btn) { btn.disabled = false; btn.textContent = 'جست‌وجوی مجدد شبکه‌های اطراف (2.4GHz)'; }
    const nets = (res && Array.isArray(res.networks)) ? res.networks : [];
    if (!nets.length) {
      if (box) box.innerHTML = '<div class="muted">هیچ شبکه 2.4GHz یافت نشد.</div>';
      return;
    }
    if (box) {
      box.innerHTML = nets.map(n => `
        <div class="wifi-row" onclick="selectScannedWifi('${escHtml(n.ssid).replace(/'/g, '&#39;')}')">
          <div class="wifi-row-main">
            <span class="wifi-ssid" dir="ltr">${escHtml(n.ssid)}</span>
            <span class="wifi-sig">${n.open ? 'بدون رمز' : 'رمزدار'}</span>
          </div>
          <span class="wifi-sig">آنتن ${faNum(n.pct || 0)}٪</span>
        </div>
      `).join('');
    }
  } catch {
    if (btn) { btn.disabled = false; btn.textContent = 'جست‌وجوی شبکه‌های وای‌فای اطراف (2.4GHz)'; }
  }
}

function toggleManualWifiBox() {
  const box = document.getElementById('wifiSelectedBox');
  if (!box) return;
  box.classList.toggle('hidden');
  if (!box.classList.contains('hidden')) {
    const sEl = document.getElementById('setWifiSsid');
    if (sEl) sEl.focus();
  }
}

function selectScannedWifi(ssid) {
  const box = document.getElementById('wifiSelectedBox');
  if (box) box.classList.remove('hidden');
  const sEl = document.getElementById('setWifiSsid');
  const pEl = document.getElementById('setWifiPass');
  if (sEl) sEl.value = ssid;
  if (pEl) { pEl.value = ''; pEl.focus(); }
  showToast(`شبکه «${ssid}» انتخاب شد؛ رمز را وارد و ذخیره کنید.`, 'ok');
}

async function testAndConnectWifi() {
  const ssid = document.getElementById('setWifiSsid').value.trim();
  const pass = document.getElementById('setWifiPass').value;
  if (!ssid) return showToast('نام شبکه وای‌فای را از لیست انتخاب یا وارد کنید.', 'err');

  const stEl = document.getElementById('wifiTestStatus');
  const btn = document.getElementById('btnTestWifi');
  if (btn) btn.disabled = true;
  if (stEl) {
    stEl.className = 'info-note mt-8';
    stEl.textContent = `در حال تست اتصال به «${ssid}» و بررسی صحت رمز عبور...` +
      (connMode === 'mqtt' ? ' (ممکن است ارتباط اینترنتی چند ثانیه قطع و دوباره برقرار شود)' : ' (لطفاً صبر کنید)');
  }
  if (_wifiTestTimer) { clearTimeout(_wifiTestTimer); _wifiTestTimer = null; }
  try {
    const res = await apiCall('/api/wifi/test_connect', { method: 'POST', body: { ssid, pass } });
    if (!res || !res.ok) {
      if (btn) btn.disabled = false;
      if (stEl) { stEl.className = 'info-note err mt-8'; stEl.textContent = (res && res.message) || 'خطا در شروع تست'; }
      return;
    }
    pollWifiTestStatus(0);
  } catch {
    if (btn) btn.disabled = false;
  }
}

async function pollWifiTestStatus(attempt) {
  const stEl = document.getElementById('wifiTestStatus');
  const btn = document.getElementById('btnTestWifi');
  const isMqtt = (connMode === 'mqtt');
  const maxTry = isMqtt ? 36 : 24;
  if (isMqtt && attempt < maxTry && (!mqttClient || !mqttClient.connected || !isConnectedNow)) {
    _wifiTestTimer = setTimeout(() => pollWifiTestStatus(attempt + 1), 1100);
    return;
  }
  try {
    const res = await apiCall('/api/wifi/test_status', { timeoutMs: isMqtt ? 6000 : 3000 });
    if (res && !res.done && attempt < maxTry) {
      _wifiTestTimer = setTimeout(() => pollWifiTestStatus(attempt + 1), isMqtt ? 1100 : 700);
      return;
    }
    if (btn) btn.disabled = false;
    if (res && res.connected) {
      const testedSsid = (res.ssid || document.getElementById('setWifiSsid').value || '').trim();
      if (stEl) {
        stEl.className = 'info-note ok mt-8';
        stEl.textContent = res.message || `اتصال موفق (${res.ip})`;
      }
      document.getElementById('setWifiPass').value = '';
      showToast(res.savedOnly ? 'وای‌فای تایید و در حافظه ذخیره شد!' : 'وای‌فای متصل و در بانک ذخیره شد!', 'ok');
      loadWifiBank();
      refreshStatus(false);
      if (isMqtt) loadDevConfigRemote(true);
      const curNm = (res.currentNetMode !== undefined) ? Number(res.currentNetMode)
                  : ((latestStatus && latestStatus.wifiNetMode !== undefined) ? Number(latestStatus.wifiNetMode) : 0);
      if (res.savedOnly || curNm === 1) {
        openWifiPostTestModal(testedSsid, res.ip || '');
      }
    } else if (res && res.done) {
      if (stEl) {
        stEl.className = 'info-note err mt-8';
        stEl.textContent = res.message || 'اتصال ناموفق بود؛ رمز عبور را بررسی کنید.';
      }
      showToast(res.message || 'خطا در اتصال وای‌فای', 'err');
    } else if (attempt < maxTry) {
      _wifiTestTimer = setTimeout(() => pollWifiTestStatus(attempt + 1), isMqtt ? 1100 : 900);
    } else {
      if (stEl) {
        stEl.className = 'info-note err mt-8';
        stEl.textContent = 'پاسخ نهایی تست وای‌فای دریافت نشد؛ وضعیت شبکه را بررسی کنید.';
      }
    }
  } catch {
    if (attempt < maxTry) {
      _wifiTestTimer = setTimeout(() => pollWifiTestStatus(attempt + 1), 1100);
    } else if (btn) {
      btn.disabled = false;
    }
  }
}

async function loadWifiBank() {
  try {
    const res = await apiCall('/api/wifi/bank');
    if (res && res.ok && Array.isArray(res.networks)) {
      mqttWifiBank = res.networks;
      renderWifiBankList(res.networks, res.staConnected ? res.activeSsid : '');
    }
  } catch {}
}

function renderWifiBankList(nets, activeSsid) {
  const box = document.getElementById('wifiBankList');
  const meta = document.getElementById('wifiBankMeta');
  if (!box) return;
  const list = Array.isArray(nets) ? nets : [];
  if (meta) {
    meta.textContent = list.length
      ? `${faNum(list.length)} شبکه ذخیره‌شده`
      : 'شبکه‌ای ذخیره نشده است.';
  }
  if (!list.length) {
    box.innerHTML = '<div class="muted">هنوز شبکه‌ای ذخیره نشده؛ با دکمه جست‌وجوی بالا یک مودم یا هات‌اسپات اضافه کنید.</div>';
    return;
  }
  box.innerHTML = list.map(item => {
    const isAct = !!item.active || (activeSsid && item.ssid === activeSsid);
    const sEsc = escHtml(item.ssid).replace(/'/g, '&#39;');
    return `
      <div class="wifi-row ${isAct ? 'active-net' : ''}">
        <div class="wifi-row-main">
          <span class="wifi-ssid" dir="ltr">${escHtml(item.ssid)}</span>
          ${isAct ? '<span class="wifi-tier live">متصل</span>' : ''}
        </div>
        <div class="row-compact">
          <button type="button" class="btn outline sm" onclick="useSavedWifi('${sEsc}')">اتصال</button>
          <button type="button" class="btn danger-outline sm" onclick="forgetSavedWifi('${sEsc}')">حذف</button>
        </div>
      </div>
    `;
  }).join('');
}

function openWifiPostTestModal(ssid, ipStr) {
  const sEsc = escHtml(ssid).replace(/'/g, '&#39;');
  openModal(`
    <h3>تأیید و انتخاب حالت شبکه</h3>
    <p>رمز عبور شبکه <strong dir="ltr">${escHtml(ssid)}</strong> با موفقیت تایید و در حافظه دستگاه ذخیره شد${ipStr ? ` (IP تست: <bdi dir="ltr">${escHtml(ipStr)}</bdi>)` : ''}.</p>
    <p class="muted mt-8">اکنون می‌خواهید دستگاه روی کدام حالت کاری قرار بگیرد؟</p>
    <div class="btn-row mt-8" style="flex-direction:column;align-items:stretch;">
      <button type="button" class="btn primary" onclick="closeModal(); showToast('شبکه فقط در حافظه ذخیره شد و هات‌اسپات حفظ گردید.', 'ok')">فقط در حافظه ذخیره بماند (حفظ حالت فعلی هات‌اسپات)</button>
      <button type="button" class="btn outline" onclick="applySavedWifiMode('${sEsc}', 2)">اتصال به این مودم و بستن هات‌اسپات (فقط مودم)</button>
      <button type="button" class="btn ghost" onclick="applySavedWifiMode('${sEsc}', 0)">اتصال به این مودم + روشن ماندن هات‌اسپات (دوگانه/اتو)</button>
    </div>
  `);
}

async function applySavedWifiMode(ssid, modeNum) {
  closeModal();
  const stEl = document.getElementById('wifiTestStatus');
  if (stEl) {
    stEl.className = 'info-note mt-8';
    stEl.textContent = `در حال اعمال حالت جدید و اتصال به «${ssid}»...`;
  }
  try {
    const res = await apiCall('/api/wifi/use', { method: 'POST', body: { ssid, applyMode: modeNum } });
    showToast((res && res.message) || 'حالت ارتباط و اتصال شبکه اعمال شد.', (res && res.ok) ? 'ok' : 'err');
    setTimeout(() => { loadWifiBank(); refreshStatus(false); }, 1800);
  } catch {}
}

async function useSavedWifi(ssid) {
  const curNm = (latestStatus && latestStatus.wifiNetMode !== undefined) ? Number(latestStatus.wifiNetMode) : 0;
  if (curNm === 1) {
    const sEsc = escHtml(ssid).replace(/'/g, '&#39;');
    openModal(`
      <h3>تغییر حالت از هات‌اسپات به مودم</h3>
      <p>دستگاه هم‌اکنون در حالت <strong>فقط مستقیم (هات‌اسپات)</strong> است. برای اتصال به <strong dir="ltr">${escHtml(ssid)}</strong>، کدام حالت را انتخاب می‌کنید؟</p>
      <div class="btn-row mt-8" style="flex-direction:column;align-items:stretch;">
        <button type="button" class="btn primary" onclick="applySavedWifiMode('${sEsc}', 2)">تغییر به «فقط مودم» (خاموش شدن هات‌اسپات)</button>
        <button type="button" class="btn outline" onclick="applySavedWifiMode('${sEsc}', 0)">تغییر به «دوگانه (هات‌اسپات + مودم)»</button>
        <button type="button" class="btn ghost" onclick="closeModal()">انصراف (ماندن در هات‌اسپات)</button>
      </div>
    `);
    return;
  }
  const box = document.getElementById('wifiSelectedBox');
  if (box) box.classList.remove('hidden');
  const stEl = document.getElementById('wifiTestStatus');
  if (stEl) {
    stEl.className = 'info-note mt-8';
    stEl.textContent = `در حال اتصال به شبکه ذخیره‌شده «${ssid}»...`;
  }
  try {
    const res = await apiCall('/api/wifi/use', { method: 'POST', body: { ssid } });
    if (res && res.ok) {
      document.getElementById('setWifiSsid').value = ssid;
      pollWifiTestStatus(0);
    } else {
      showToast((res && res.message) || 'خطا در اتصال', 'err');
    }
  } catch {}
}

async function forgetSavedWifi(ssid) {
  try {
    const res = await apiCall('/api/wifi/forget', { method: 'POST', body: { ssid } });
    showToast(res.message || 'حذف شد.', res.ok ? 'ok' : 'err');
    loadWifiBank();
    refreshStatus(false);
  } catch {}
}

function applyMqttPreset(kind) {
  const userEl = document.getElementById('setMqttUser');
  const pfxEl = document.getElementById('setMqttPrefix');
  const devEl = document.getElementById('setMqttDevId');
  const webCidEl = document.getElementById('setMqttWebCid');
  document.getElementById('setMqttHost').value = DEFAULT_MQTT_HOST;
  document.getElementById('setMqttPort').value = DEFAULT_MQTT_PORT;
  document.getElementById('setMqttWsUrl').value = DEFAULT_MQTT_WS_URL;
  document.getElementById('chkMqttExactCid').checked = true;
  if (kind === 'mqttcloud') {
    const u = userEl ? userEl.value.trim() : '';
    if (pfxEl && !pfxEl.value.trim()) {
      pfxEl.value = u || 'mushroom_bnj1';
    }
    if (userEl && !u) userEl.value = 'mushroom_bnj1';
    if (devEl && (!devEl.value.trim() || /^mh_[0-9a-f]{8}$/i.test(devEl.value.trim()))) {
      devEl.value = 'mh_board1';
    }
    if (webCidEl && !webCidEl.value.trim()) {
      webCidEl.value = 'mh_web1';
    }
  }
  showToast('تنظیمات پیش‌فرض سرور ایران (mqttcloud.ir) پر شد؛ در صورت نیاز رمز را وارد و ذخیره کنید.', 'ok');
}

function readMqttFormValues() {
  const host = document.getElementById('setMqttHost').value.trim() || DEFAULT_MQTT_HOST;
  const port = Math.max(1, Math.min(65535, parseInt(enDigits(document.getElementById('setMqttPort').value || String(DEFAULT_MQTT_PORT)), 10) || DEFAULT_MQTT_PORT));
  const wsUrl = document.getElementById('setMqttWsUrl').value.trim() || DEFAULT_MQTT_WS_URL;
  const username = document.getElementById('setMqttUser').value.trim();
  const password = document.getElementById('setMqttPass').value;
  const topicPrefix = normalizeTopicPrefixJs(document.getElementById('setMqttPrefix').value);
  const webClientId = document.getElementById('setMqttWebCid').value.trim();
  const deviceId = document.getElementById('setMqttDevId').value.trim();
  const exactClientId = !!document.getElementById('chkMqttExactCid').checked;
  const pwaBaseUrl = document.getElementById('setMqttPwaUrl').value.trim() || DEFAULT_PWA_BASE_URL;
  const aesKeyHex = document.getElementById('setMqttKeyHex').value.trim().toLowerCase();
  const enabled = !!document.getElementById('chkMqttEn').checked;
  return { enabled, brokerHost: host, brokerPort: port, wsUrl, username, password, topicPrefix, webClientId, deviceId, exactClientId, pwaBaseUrl, aesKeyHex };
}

async function saveMqttSettings() {
  const f = readMqttFormValues();
  const oldProf = loadMqttProfile() || {};
  const critChanged = (!f.enabled) ||
    (oldProf.brokerHost && f.brokerHost !== oldProf.brokerHost) ||
    (oldProf.brokerPort && Number(f.brokerPort) !== Number(oldProf.brokerPort)) ||
    (oldProf.username !== undefined && f.username !== oldProf.username) ||
    (f.password.length > 0) ||
    (oldProf.deviceId && f.deviceId !== oldProf.deviceId) ||
    (oldProf.aesKeyHex && f.aesKeyHex !== oldProf.aesKeyHex) ||
    (normalizeTopicPrefixJs(oldProf.topicPrefix || '') !== f.topicPrefix);
  if (connMode === 'mqtt' && critChanged) {
    const msg = !f.enabled
      ? 'خاموش کردن اینترنت MQTT از راه دور، ارتباط اینترنتی فعلی را قطع می‌کند و روشن کردن مجدد آن فقط در سالن ممکن خواهد بود. ادامه می‌دهید؟'
      : 'تغییر مشخصات کارگزار، رمز یا کلید MQTT باعث قطع موقت و اتصال مجدد با تنظیمات جدید می‌شود. ادامه می‌دهید؟';
    if (!confirm(msg)) return;
  }
  if (!f.deviceId || !/^[A-Za-z0-9_-]{3,23}$/.test(f.deviceId)) {
    return showToast('شناسه دستگاه باید فقط شامل حروف انگلیسی، عدد یا _ و حداقل ۳ کاراکتر باشد.', 'err');
  }
  if (f.webClientId && !/^[A-Za-z0-9_-]{2,26}$/.test(f.webClientId)) {
    return showToast('Client ID وب/گوشی باید فقط شامل حروف انگلیسی، عدد، - یا _ باشد.', 'err');
  }
  if (!/^[0-9a-f]{32}$/.test(f.aesKeyHex)) {
    return showToast('کلید رمزنگاری AES باید دقیقاً ۳۲ کاراکتر Hex (حروف a-f و اعداد 0-9) باشد.', 'err');
  }
  const body = {
    enabled: f.enabled,
    brokerHost: f.brokerHost,
    brokerPort: f.brokerPort,
    wsUrl: f.wsUrl,
    username: f.username,
    deviceId: f.deviceId,
    aesKeyHex: f.aesKeyHex,
    topicPrefix: f.topicPrefix,
    webClientId: f.webClientId,
    exactClientId: f.exactClientId,
    pwaBaseUrl: f.pwaBaseUrl
  };
  if (f.password.length > 0) {
    body.setPassword = true;
    body.password = f.password;
  }
  try {
    const res = await apiCall('/api/cmd/mqtt', { method: 'POST', body });
    if (res && res.ok) {
      const mRes = res.mqtt || {};
      const existing = loadMqttProfile() || {};
      const nextProf = {
        wsUrl: mRes.wsUrl || f.wsUrl,
        brokerHost: mRes.brokerHost || f.brokerHost,
        brokerPort: mRes.brokerPort || f.brokerPort,
        username: (mRes.username !== undefined) ? mRes.username : f.username,
        password: f.password.length > 0 ? f.password : (existing.password || ''),
        deviceId: mRes.deviceId || f.deviceId,
        aesKeyHex: mRes.aesKeyHex || f.aesKeyHex,
        topicPrefix: (mRes.topicPrefix !== undefined) ? mRes.topicPrefix : f.topicPrefix,
        webClientId: (mRes.webClientId !== undefined) ? mRes.webClientId : f.webClientId,
        pwaBaseUrl: mRes.pwaBaseUrl || f.pwaBaseUrl
      };
      saveMqttProfileLocal(nextProf);
      document.getElementById('setMqttPass').value = '';
      if (connMode === 'mqtt' && f.enabled && critChanged) {
        setTimeout(() => startMqttTransport(nextProf), 1300);
      }
    }
    showToast((res && res.message) || 'تنظیمات اینترنت MQTT ذخیره شد.', (res && res.ok) ? 'ok' : 'err');
    refreshStatus(false);
  } catch {}
}

async function regenMqttKey() {
  if (connMode === 'mqtt') {
    if (!confirm('تولید کلید امن جدید باعث قطع موقت نشست و تغییر کلید رمزنگاری می‌شود؛ کلید جدید به‌صورت خودکار در این مرورگر ذخیره خواهد شد، اما برای گوشی‌های دیگر باید QR/لینک جدید بفرستید. ادامه می‌دهید؟')) {
      return;
    }
  }
  try {
    const res = await apiCall('/api/cmd/mqtt', { method: 'POST', body: { regenerateKey: true } });
    if (res && res.ok) {
      const mRes = res.mqtt || {};
      if (mRes.aesKeyHex) {
        const keyEl = document.getElementById('setMqttKeyHex');
        if (keyEl) keyEl.value = mRes.aesKeyHex;
        const curProf = loadMqttProfile();
        if (curProf) {
          curProf.aesKeyHex = mRes.aesKeyHex;
          saveMqttProfileLocal(curProf);
          if (connMode === 'mqtt') {
            setTimeout(() => startMqttTransport(curProf), 1300);
          }
        }
      }
      showToast('کلید امن جدید تولید و ذخیره شد؛ کد اتصال PWA را مجدد کپی کنید.', 'ok');
      await refreshStatus(true);
      if (connMode === 'mqtt') loadDevConfigRemote(true);
    } else {
      showToast((res && res.message) || 'خطا در تولید کلید', 'err');
    }
  } catch {}
}

function buildCurrentPairingPayload() {
  const f = readMqttFormValues();
  const saved = loadMqttProfile() || {};
  const devId = f.deviceId || saved.deviceId || '';
  const keyHex = (/^[0-9a-f]{32}$/.test(f.aesKeyHex) ? f.aesKeyHex : '') || (saved.aesKeyHex || '');
  if (!devId || !/^[0-9a-f]{32}$/.test(keyHex)) {
    showToast('ابتدا شناسه دستگاه و کلید ۳۲ کاراکتری معتبر را تنظیم و ذخیره کنید (یا کد #mh= را وارد نمایید).', 'err');
    return null;
  }
  const prof = {
    wsUrl: f.wsUrl || saved.wsUrl || DEFAULT_MQTT_WS_URL,
    brokerHost: f.brokerHost || saved.brokerHost || DEFAULT_MQTT_HOST,
    brokerPort: f.brokerPort || saved.brokerPort || DEFAULT_MQTT_PORT,
    username: f.username || saved.username || '',
    password: f.password || saved.password || '',
    deviceId: devId,
    aesKeyHex: keyHex,
    topicPrefix: f.topicPrefix || saved.topicPrefix || '',
    webClientId: f.webClientId || saved.webClientId || '',
    pwaBaseUrl: f.pwaBaseUrl || saved.pwaBaseUrl || DEFAULT_PWA_BASE_URL
  };
  saveMqttProfileLocal(prof);
  const tok = encodePairingToken(prof);
  let baseLink = (prof.pwaBaseUrl || DEFAULT_PWA_BASE_URL).trim();
  if (isFileOrRemoteHost() && window.location && /^https?:/i.test(window.location.protocol)) {
    baseLink = window.location.href.split('#')[0];
  }
  const fullText = baseLink + tok;
  return { prof, tok, fullText };
}

async function copyTextSafe(txt, okMsg) {
  try {
    if (navigator.clipboard && navigator.clipboard.writeText) {
      await navigator.clipboard.writeText(txt);
      showToast(okMsg, 'ok');
      return true;
    }
  } catch {}
  return false;
}

async function copyPwaPairingLink() {
  const info = buildCurrentPairingPayload();
  if (!info) return;
  const ok = await copyTextSafe(info.fullText, 'لینک کامل اتصال کپی شد (مناسب ارسال به گوشی و مرورگر).');
  if (!ok) showQrPairingModal();
}

async function copyRawPairingToken() {
  const info = buildCurrentPairingPayload();
  if (!info) return;
  const ok = await copyTextSafe(info.tok, 'فقط کد اتصال (#mh=...) کپی شد.');
  if (!ok) showToast('لطفاً کد را از کادر متنی انتخاب و کپی کنید.', 'err');
}

function showQrPairingModal() {
  const info = buildCurrentPairingPayload();
  if (!info) return;
  const qrSvg = (window.MqttCryptoBridge && window.MqttCryptoBridge.makeQrSvg)
    ? window.MqttCryptoBridge.makeQrSvg(info.fullText, 210)
    : '';
  openModal(`
    <h3>کد اتصال سریع (QR Code و اشتراک‌گذاری)</h3>
    ${qrSvg ? `<div class="qr-wrap">${qrSvg}</div>` : ''}
    <div class="field">
      <label>لینک آماده سایت + کد اتصال</label>
      <textarea rows="3" dir="ltr" readonly onclick="this.select()">${escHtml(info.fullText)}</textarea>
    </div>
    <div class="btn-row">
      <button class="btn primary" onclick="copyPwaPairingLink()">کپی لینک کامل سایت</button>
      <button class="btn outline" onclick="copyRawPairingToken()">کپی فقط کد (#mh=...)</button>
      <button class="btn ghost" onclick="sharePwaPairingLink()">ارسال مستقیم</button>
      <button class="btn ghost" onclick="closeModal()">بستن</button>
    </div>
  `);
}

async function sharePwaPairingLink() {
  const info = buildCurrentPairingPayload();
  if (!info) return;
  if (navigator.share) {
    try {
      await navigator.share({
        title: 'کد اتصال کنترلر هوشمند سالن قارچ',
        text: info.fullText
      });
      return;
    } catch {}
  }
  copyPwaPairingLink();
}

function applyLocalDevicePatch(patch) {
  if (!latestStatus || !patch) return;
  if (!latestStatus.deviceConfig) latestStatus.deviceConfig = {};
  Object.keys(patch).forEach((k) => {
    if (k === 'wifiNetMode') latestStatus.wifiNetMode = Number(patch[k]);
    else if (k === 'apIdleOffMin') latestStatus.apIdleOffMin = Number(patch[k]);
    else if (k !== 'setHotspot' && k !== 'apPass' && k !== 'setGuestPass' && k !== 'smsGuestPass') {
      latestStatus.deviceConfig[k] = patch[k];
    }
  });
  updateSettingsSummaries(latestStatus);
}

async function saveDisplayBuzzSettings() {
  const body = {
    buzzerKeyClick: !!document.getElementById('chkBuzzClick').checked,
    buzzerAlarm: !!document.getElementById('chkBuzzAlarm').checked,
    oledAutoReturnSec: parseInt(document.getElementById('setOledAutoRet').value, 10),
    oledStandbyMin: parseInt(document.getElementById('setOledStandby').value, 10),
    oledWakeOnAlarm: !!document.getElementById('chkOledWakeAlm').checked,
    oledWakeOnOutOfRange: !!document.getElementById('chkOledWakeRng').checked
  };
  try {
    const res = await apiCall('/api/cmd/device', { method: 'POST', body });
    if (res && res.ok !== false) applyLocalDevicePatch(body);
    showToast(res.message || 'تنظیمات نمایشگر و بازر ذخیره شد.');
    if (connMode === 'mqtt') loadDevConfigRemote(true);
    else refreshStatus(false);
  } catch {}
}

async function testBuzzerNow() {
  try {
    const res = await apiCall('/api/cmd/buzzer', { method: 'POST', body: {} });
    showToast(res.message || 'تست بازر اجرا شد.');
  } catch {}
}

async function saveSmsSettings() {
  const nums = [
    enDigits(document.getElementById('setSmsNum0').value),
    enDigits(document.getElementById('setSmsNum1').value),
    enDigits(document.getElementById('setSmsNum2').value)
  ];
  const gp = document.getElementById('setSmsGuestPass').value;
  const body = {
    smsAuthNumbers: nums,
    smsPersian: document.getElementById('setSmsPersian').value === '1',
    smsAlertCompost: !!document.getElementById('chkSmsCompost').checked,
    smsAlertSensor: !!document.getElementById('chkSmsSensor').checked,
    smsAlertTempExtreme: !!document.getElementById('chkSmsExtreme').checked,
    smsAlertPower: !!document.getElementById('chkSmsPower').checked,
    smsVoiceCallEnable: !!document.getElementById('chkSmsCall').checked,
    smsRetry1Min: Math.max(1, parseInt(enDigits(document.getElementById('setRetry1Min').value || '10'), 10)),
    smsRetry2Min: Math.max(1, parseInt(enDigits(document.getElementById('setRetry2Min').value || '30'), 10)),
    simUssdCode: enDigits(document.getElementById('setUssdCode').value) || '*140*11#'
  };
  if (gp.length > 0) {
    body.setGuestPass = true;
    body.smsGuestPass = gp;
  }
  const redialMin = Math.max(0, Math.min(120, parseInt(enDigits(document.getElementById('setCallRedialMin').value || '2'), 10) || 0));
  const stopCallOnReject = !!document.getElementById('chkStopCallReject').checked;
  try {
    const res = await apiCall('/api/cmd/device', { method: 'POST', body });
    await apiCall('/api/cmd/aux', { method: 'POST', body: { callRedialMin: redialMin, stopCallOnReject } });
    if (res && res.ok !== false) applyLocalDevicePatch(body);
    showToast(res.message || 'تنظیمات پیامک و تماس ذخیره شد.', res.ok ? 'ok' : 'err');
    if (res.ok && gp.length > 0) document.getElementById('setSmsGuestPass').value = '';
    if (connMode === 'mqtt') loadDevConfigRemote(true);
    else refreshStatus(false);
  } catch {}
}

const AUX_INPUT_META = [
  { idx: 0, gpio: 36, lbl: 'ورودی ۱ (پایه ۳۶ / VP)' },
  { idx: 1, gpio: 39, lbl: 'ورودی ۲ (پایه ۳۹ / VN)' },
  { idx: 2, gpio: 15, lbl: 'ورودی ۳ (پایه ۱۵ — رزرو بدون DS18B20)' }
];

function buildAuxInputsSkeleton() {
  const wrap = document.getElementById('auxInputsWrap');
  if (!wrap || wrap.children.length === AUX_INPUT_META.length) return;
  wrap.innerHTML = AUX_INPUT_META.map(m => `
    <div class="aux-in-card" id="auxCard${m.idx}">
      <div class="aux-in-head">
        <strong>${m.lbl}</strong>
        <span class="aux-pin-pill" id="auxRaw${m.idx}">وضعیت پین: آزاد</span>
      </div>
      <div class="switch-row">
        <span>فعال‌سازی هشدار این ورودی</span>
        <input type="checkbox" id="auxEn${m.idx}" class="chk">
      </div>
      <div class="aux-presets">
        <button type="button" class="btn ghost sm" onclick="setAuxPreset(${m.idx}, 'سنسور حرکتی اتاق مجاور', true)">حرکتی PIR</button>
        <button type="button" class="btn ghost sm" onclick="setAuxPreset(${m.idx}, 'سنسور درب اتاق مجاور', false)">مگنت درب</button>
        <button type="button" class="btn ghost sm" onclick="setAuxPreset(${m.idx}, 'سنسور دود و حریق', true)">دود / حریق</button>
        <button type="button" class="btn ghost sm" onclick="setAuxPreset(${m.idx}, 'سنسور نشت آب', false)">نشت آب</button>
      </div>
      <div class="grid-2">
        <div class="field"><label>نام سنسور در پیامک هشدار</label><input type="text" id="auxName${m.idx}" placeholder="نام دلخواه..."></div>
        <div class="field">
          <label>منطق تحریک ورودی</label>
          <select id="auxActH${m.idx}">
            <option value="1">تحریک با ولتاژ بالا (3.3V — مثل PIR)</option>
            <option value="0">تحریک با اتصال منفی (GND — کلید/مگنت)</option>
          </select>
        </div>
      </div>
      <div class="grid-3">
        <label class="confirm-chk-row"><input type="checkbox" id="auxSms${m.idx}" class="chk"><span>پیامک</span></label>
        <label class="confirm-chk-row"><input type="checkbox" id="auxCall${m.idx}" class="chk"><span>تماس صوتی</span></label>
        <label class="confirm-chk-row"><input type="checkbox" id="auxBuz${m.idx}" class="chk"><span>آژیر بازر</span></label>
      </div>
    </div>
  `).join('');
}

function setAuxPreset(idx, name, activeHigh) {
  const nEl = document.getElementById('auxName' + idx);
  const aEl = document.getElementById('auxActH' + idx);
  const eEl = document.getElementById('auxEn' + idx);
  if (nEl) nEl.value = name;
  if (aEl) aEl.value = activeHigh ? '1' : '0';
  if (eEl) eEl.checked = true;
}

function renderAuxLiveStates(st) {
  const s = st.sensors || {};
  const aux = st.auxConfig || {};
  const badge = document.getElementById('auxLiveTempBadge');
  const src = Number(aux.roomTempSource || 0);
  if (badge) {
    if (src === 0) {
      badge.textContent = 'غیرفعال';
      badge.className = 'badge badge-idle mr-4';
    } else if (s.auxRoomTempValid) {
      const alm = !!(st.alerts && st.alerts.auxRoomTemp);
      badge.textContent = faFixed(s.auxRoomTemp, 1) + '°C';
      badge.className = 'badge mr-4 ' + (alm ? 'badge-emrg' : 'badge-cool');
    } else {
      badge.textContent = 'سنسور قطع';
      badge.className = 'badge badge-emrg mr-4';
    }
  }
  const rawArr = s.auxInputRaw || [false, false, false];
  for (let i = 0; i < 3; i++) {
    const pEl = document.getElementById('auxRaw' + i);
    if (!pEl) continue;
    if (i === 2 && src === 2) {
      pEl.textContent = 'در اختیار سنسور دما (پایه ۱۵)';
      pEl.className = 'aux-pin-pill';
    } else {
      const hit = !!rawArr[i];
      pEl.textContent = hit ? 'وضعیت پین: تحریک‌شده!' : 'وضعیت پین: آزاد';
      pEl.className = 'aux-pin-pill' + (hit ? ' hit' : '');
    }
  }
}

async function saveAuxSettings() {
  const num = (id, def) => {
    const v = parseFloat(enDigits(document.getElementById(id).value || ''));
    return Number.isNaN(v) ? def : v;
  };
  const intV = (id, def) => {
    const v = parseInt(enDigits(document.getElementById(id).value || ''), 10);
    return Number.isNaN(v) ? def : v;
  };
  const rMin = num('auxTMin', 5);
  const rMax = num('auxTMax', 40);
  if (rMin >= rMax) {
    return showToast('حداقل دمای اتاق مجاور باید کمتر از حداکثر دما باشد.', 'err');
  }
  const inputs = [];
  for (let i = 0; i < 3; i++) {
    inputs.push({
      enabled: !!(document.getElementById('auxEn' + i) || {}).checked,
      name: ((document.getElementById('auxName' + i) || {}).value || '').trim(),
      activeHigh: ((document.getElementById('auxActH' + i) || {}).value || '1') === '1',
      alertSms: !!(document.getElementById('auxSms' + i) || {}).checked,
      alertCall: !!(document.getElementById('auxCall' + i) || {}).checked,
      alertBuzzer: !!(document.getElementById('auxBuz' + i) || {}).checked
    });
  }
  const body = {
    roomTempSource: parseInt(document.getElementById('auxTempSource').value, 10) || 0,
    roomTempMin: rMin,
    roomTempMax: rMax,
    roomTempOffset: num('auxTOff', 0),
    roomTempAlertSms: !!document.getElementById('chkAuxTSms').checked,
    roomTempAlertCall: !!document.getElementById('chkAuxTCall').checked,
    roomTempAlertBuzzer: !!document.getElementById('chkAuxTBuz').checked,
    digitalCooldownMin: Math.max(1, Math.min(120, intV('auxCooldownMin', 5))),
    inputs
  };
  try {
    const res = await apiCall('/api/cmd/aux', { method: 'POST', body });
    showToast(res.message || 'تنظیمات اتاق مجاور ذخیره شد.', res.ok ? 'ok' : 'err');
    refreshStatus(false);
  } catch {}
}

async function sendTestSmsNow() {
  const num = enDigits(document.getElementById('setSmsNum0').value);
  if (!num) return showToast('ابتدا شماره مجاز اول را وارد کنید.', 'err');
  try {
    const res = await apiCall('/api/sms/test', { method: 'POST', body: { number: num } });
    showToast(res.message || 'پیامک تست ارسال شد.', res.ok ? 'ok' : 'err');
  } catch {}
}

async function runUssdNow() {
  const code = enDigits(document.getElementById('setUssdCode').value) || '*140*11#';
  try {
    const res = await apiCall('/api/sms/ussd', { method: 'POST', body: { code } });
    showToast(res.message || 'درخواست اعتبار ارسال شد.', res.ok ? 'ok' : 'err');
    refreshStatus(false);
    if (connMode === 'mqtt') {
      setTimeout(() => loadDevConfigRemote(true), 6000);
    }
  } catch {}
}

// =====================================================================
// صندوق پیامک‌های ورودی روی SD و پشتیبان‌گیری/بازیابی تنظیمات NVS
// =====================================================================
let activeInboxThreadId = '';
let smsInboxFilter = 'all';
let smsInboxCachedThreads = [];
let _smsMsgCache = [];

function setSmsInboxFilter(f, btn) {
  smsInboxFilter = f || 'all';
  document.querySelectorAll('#smsInboxFilterBar .seg-btn').forEach(b => b.classList.toggle('active', b === btn));
  renderSmsInboxThreadList();
}

function renderSmsInboxThreadList() {
  const box = document.getElementById('smsInboxBox');
  if (!box) return;
  const list = smsInboxCachedThreads.filter(th => {
    const st = String(th.lastStatus || '');
    if (smsInboxFilter === 'tx') return st.startsWith('ارسالی');
    if (smsInboxFilter === 'auth') return st.includes('مجاز') || st.includes('مهمان');
    if (smsInboxFilter === 'other') return !st.startsWith('ارسالی') && !st.includes('مجاز') && !st.includes('مهمان');
    return true;
  });
  if (!list.length) {
    box.innerHTML = smsInboxCachedThreads.length
      ? '<p class="muted">پیامکی در این دسته‌بندی وجود ندارد.</p>'
      : '<p class="muted">هیچ پیامکی در صندوق ذخیره نشده است.</p>';
    return;
  }
  box.innerHTML = list.map(th => {
    const tidEsc = escHtml(th.id).replace(/'/g, '&#39;');
    const sndEsc = escHtml(th.sender).replace(/'/g, '&#39;');
    const isTx = String(th.lastStatus || '').startsWith('ارسالی');
    const badge = isTx ? '<span class="inbox-dir-pill tx">ارسالی</span>' : '<span class="inbox-dir-pill rx">دریافتی</span>';
    return `
      <div class="inbox-thread" onclick="openSmsInboxThread('${tidEsc}', '${sndEsc}')">
        <div class="inbox-th-top">
          <span>${badge} <bdi dir="ltr">${escHtml(th.sender || th.id)}</bdi></span>
          <span class="inbox-th-meta">${faNum(th.count)} پیام • ${escHtml(faNum(th.lastDate || ''))} ${escHtml(faNum(th.lastTime || ''))}</span>
        </div>
        <div class="inbox-th-prev">${escHtml(th.lastMsg || '')}</div>
      </div>
    `;
  }).join('');
}

async function loadSmsInboxThreads(showFeedback = false) {
  const box = document.getElementById('smsInboxBox');
  if (!box) return;
  activeInboxThreadId = '';
  try {
    const res = await apiCall('/api/sms/inbox');
    if (!res || !res.ok || !Array.isArray(res.threads)) {
      box.innerHTML = '<p class="muted">خطا در خواندن صندوق پیامک‌های کارت SD.</p>';
      return;
    }
    smsInboxCachedThreads = res.threads.slice().sort((a, b) => {
      const ka = `${a.lastDate || ''} ${a.lastTime || ''}`;
      const kb = `${b.lastDate || ''} ${b.lastTime || ''}`;
      return kb.localeCompare(ka);
    });
    renderSmsInboxThreadList();
    if (showFeedback) showToast('صندوق پیامک بروزرسانی شد', 'ok');
  } catch {
    box.innerHTML = '<p class="muted">خطا در ارتباط با دستگاه برای خواندن صندوق پیامک.</p>';
  }
}

async function openSmsInboxThread(threadId, senderTitle) {
  const box = document.getElementById('smsInboxBox');
  if (!box) return;
  activeInboxThreadId = threadId;
  try {
    const res = await apiCall('/api/sms/inbox?id=' + encodeURIComponent(threadId));
    if (!res || !res.ok || !Array.isArray(res.messages)) {
      box.innerHTML = '<p class="muted">خطا در خواندن پیام‌های این سرشماره.</p>';
      return;
    }
    const tidEsc = escHtml(threadId).replace(/'/g, '&#39;');
    const sndDisplay = senderTitle || threadId;
    const sndEsc = escHtml(sndDisplay).replace(/'/g, '&#39;');
    const canReply = /^\+?[0-9]{4,18}$/.test(String(sndDisplay).replace(/[\s-]/g, '')) || /^09[0-9]{9}$/.test(threadId);
    const msgs = res.messages.slice().sort((a, b) => (a.idx ?? 0) - (b.idx ?? 0));
    _smsMsgCache = msgs;

    const head = `
      <div class="btn-row">
        <button class="btn outline sm" onclick="loadSmsInboxThreads()">بازگشت به همه سرشماره‌ها</button>
        <button class="btn danger-outline sm" onclick="deleteSmsInboxThread('${tidEsc}')">حذف کل این گفتگو</button>
      </div>
      <div class="sub-grp-title mt-8" dir="ltr">${escHtml(sndDisplay)}</div>
    `;
    const rows = msgs.map((m, i) => {
      const isTx = (m.dir === 'tx') || String(m.status || '').startsWith('ارسالی');
      const idxAttr = (m.idx !== undefined && m.idx !== null) ? Number(m.idx) : -1;
      return `
        <div class="inbox-msg ${isTx ? 'tx' : 'rx'}">
          <div class="inbox-msg-top">
            <span class="inbox-dir-pill ${isTx ? 'tx' : 'rx'}">${isTx ? 'ارسالی' : 'دریافتی'} • ${escHtml(m.status || '')}</span>
            <span>${escHtml(faNum(m.date || ''))} — ${escHtml(faNum(m.time || ''))}</span>
          </div>
          <div class="inbox-msg-body">${escHtml(m.msg || '')}</div>
          <div class="inbox-msg-foot">
            <button type="button" class="btn ghost sm" onclick="copySmsMsgText(${i})">کپی متن</button>
            ${idxAttr >= 0 ? `<button type="button" class="inbox-msg-del" onclick="deleteSmsInboxMessage('${tidEsc}', '${sndEsc}', ${idxAttr})">حذف پیام</button>` : ''}
          </div>
        </div>
      `;
    }).join('');
    const composer = canReply ? `
      <div class="inbox-reply-bar">
        <textarea id="inboxReplyText" placeholder="نوشتن پیامک جدید به ${escHtml(sndDisplay)}..."></textarea>
        <button type="button" class="btn primary sm" onclick="sendReplyFromInbox('${tidEsc}', '${sndEsc}')">ارسال</button>
      </div>
    ` : '<p class="muted mt-8">این سرشماره متنی/خدماتی است و امکان ارسال پاسخ مستقیم به آن وجود ندارد.</p>';

    box.innerHTML = head + `<div id="inboxChatList" class="inbox-chat-list">${rows || '<p class="muted">پیامی در این گفتگو وجود ندارد.</p>'}</div>` + composer;
    const chatList = document.getElementById('inboxChatList');
    if (chatList) chatList.scrollTop = chatList.scrollHeight;
  } catch {
    box.innerHTML = '<p class="muted">خطا در بارگذاری گفتگو.</p>';
  }
}

function copySmsMsgText(cacheIdx) {
  const item = _smsMsgCache[cacheIdx];
  if (!item || !item.msg) return;
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(item.msg).then(() => showToast('متن پیام کپی شد.', 'ok')).catch(() => {});
  }
}

async function sendReplyFromInbox(threadId, targetNum) {
  const el = document.getElementById('inboxReplyText');
  if (!el) return;
  const text = el.value.trim();
  if (!text) return showToast('متن پیامک را وارد کنید.', 'err');
  try {
    const res = await apiCall('/api/sms/send', { method: 'POST', body: { number: targetNum, text } });
    showToast((res && res.message) || 'ارسال شد.', (res && res.ok) ? 'ok' : 'err');
    if (res && res.ok) {
      el.value = '';
      setTimeout(() => {
        if (activeInboxThreadId === threadId) openSmsInboxThread(threadId, targetNum);
      }, 4000);
    }
  } catch {}
}

function openNewSmsComposerModal() {
  openModal(`
    <h3>ارسال پیامک جدید از طریق ماژول</h3>
    <div class="field">
      <label>شماره موبایل گیرنده</label>
      <input type="text" id="newSmsNum" dir="ltr" placeholder="09120000000">
    </div>
    <div class="field mt-8">
      <label>متن پیامک</label>
      <textarea id="newSmsBody" rows="3" placeholder="متن پیامک را بنویسید..."></textarea>
    </div>
    <div class="btn-row mt-8">
      <button type="button" class="btn primary" onclick="submitNewSmsComposer()">ارسال پیامک</button>
      <button type="button" class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

async function submitNewSmsComposer() {
  const num = enDigits(document.getElementById('newSmsNum').value.trim());
  const text = document.getElementById('newSmsBody').value.trim();
  if (!num || num.length < 4) return showToast('شماره گیرنده معتبر وارد کنید.', 'err');
  if (!text) return showToast('متن پیامک نمی‌تواند خالی باشد.', 'err');
  try {
    const res = await apiCall('/api/sms/send', { method: 'POST', body: { number: num, text } });
    showToast((res && res.message) || 'در صف ارسال قرار گرفت.', (res && res.ok) ? 'ok' : 'err');
    if (res && res.ok) {
      closeModal();
      setTimeout(() => loadSmsInboxThreads(false), 4500);
    }
  } catch {}
}

function deleteSmsInboxMessage(threadId, senderTitle, msgIdx) {
  openTwoStepDeleteModal({
    title: 'حذف تک‌پیام از گفتگو',
    step1Html: 'آیا می‌خواهید فقط این یک پیام را از کارت حافظه حذف کنید؟',
    step2Warn: 'پس از حذف، این پیام از فایل گفتگوی کارت حافظه قابل بازیابی نخواهد بود.',
    confirmText: 'حذف این پیام',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/sms/inbox/delete', { method: 'POST', body: { id: threadId, idx: msgIdx } });
        showToast((res && res.message) || 'حذف شد.', (res && res.ok) ? 'ok' : 'err');
        if (res && res.ok) {
          if (_smsMsgCache.length <= 1) loadSmsInboxThreads();
          else openSmsInboxThread(threadId, senderTitle);
        }
      } catch {}
    }
  });
}

function deleteSmsInboxThread(threadId) {
  openTwoStepDeleteModal({
    title: 'حذف گفتگوی پیامکی',
    step1Html: 'آیا می‌خواهید تمام پیامک‌های ذخیره‌شده این سرشماره را از کارت حافظه پاک کنید؟',
    step2Warn: 'فایل گفتگوی انتخاب‌شده از پوشه <strong>/inbox</strong> حذف خواهد شد.',
    confirmText: 'حذف گفتگو',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/sms/inbox/delete', { method: 'POST', body: { id: threadId } });
        showToast(res.message || 'حذف شد.', res.ok ? 'ok' : 'err');
        loadSmsInboxThreads();
      } catch {}
    }
  });
}

function clearAllSmsInbox() {
  openTwoStepDeleteModal({
    title: 'پاک‌سازی کامل صندوق پیامک‌ها',
    step1Html: 'آیا می‌خواهید تمام فایل‌ها و سرشماره‌های داخل صندوق پیامک کارت SD پاک شوند؟',
    step2Warn: 'تمام پیامک‌های ورودی ذخیره‌شده در <strong>/inbox</strong> حذف خواهند شد.',
    confirmText: 'تأیید نهایی و پاک‌سازی صندوق',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/sms/inbox/delete', { method: 'POST', body: { all: true } });
        showToast(res.message || 'صندوق پیامک پاک شد.', res.ok ? 'ok' : 'err');
        loadSmsInboxThreads();
      } catch {}
    }
  });
}

async function backupDownloadPhone() {
  try {
    let blob = null;
    if (connMode === 'mqtt') {
      showToast('در حال دریافت فایل پشتیبان از دستگاه...', 'ok');
      const res = await apiCall('/api/backup/export?download=1', { timeoutMs: 18000 });
      if (!res || res.ok === false || !res.backupVersion) {
        throw new Error((res && res.message) || 'خطا در دریافت فایل پشتیبان');
      }
      blob = new Blob([JSON.stringify(res, null, 2)], { type: 'application/json;charset=utf-8' });
    } else {
      const headers = {};
      if (authToken) headers['X-Auth-Token'] = authToken;
      const resp = await fetch(resolveDirectUrl('/api/backup/export?download=1'), { headers });
      if (!resp.ok) throw new Error('خطا در دریافت فایل پشتیبان');
      blob = await resp.blob();
    }
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = 'mushroom_backup.json';
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1500);
    showToast('فایل پشتیبان روی گوشی دانلود شد.', 'ok');
  } catch (e) {
    showToast(e.message || 'خطا در دانلود فایل پشتیبان', 'err');
  }
}

async function backupSaveToSd() {
  try {
    const res = await apiCall('/api/backup/export?saveSd=1');
    showToast(res.message || 'ذخیره انجام شد.', res.ok ? 'ok' : 'err');
  } catch {}
}

function restoreBackupFromSd() {
  openTwoStepDeleteModal({
    title: 'بازیابی تنظیمات از کارت SD',
    step1Html: 'آیا می‌خواهید تنظیمات NVS (شماره‌ها، کالیبراسیون، رمزها و تنظیمات برنامه فعال) را از فایل <strong>/backup_config.json</strong> روی کارت حافظه بازیابی کنید؟',
    step2Warn: 'تمامی تنظیمات فعلی دستگاه با مقادیر فایل پشتیبان کارت حافظه جایگزین می‌شوند.',
    confirmText: 'بازیابی تنظیمات از SD',
    onConfirm: async () => {
      try {
        const res = await apiCall('/api/backup/restore', { method: 'POST', body: { fromSd: true } });
        showToast(res.message || 'بازیابی انجام شد.', res.ok ? 'ok' : 'err');
        if (res.ok) refreshStatus(true);
      } catch {}
    }
  });
}

function restoreBackupFromFile(inp) {
  const file = inp && inp.files && inp.files[0];
  if (!file) return;
  const reader = new FileReader();
  reader.onload = () => {
    try {
      const parsed = JSON.parse(String(reader.result || '{}'));
      openTwoStepDeleteModal({
        title: 'بازیابی تنظیمات از فایل گوشی',
        step1Html: `آیا می‌خواهید تنظیمات فایل <strong>${escHtml(file.name)}</strong> روی کنترلر اعمال و ذخیره شوند؟`,
        step2Warn: 'تمامی تنظیمات فعلی دستگاه (شماره‌ها، رمزها، وای‌فای و کالیبراسیون) با فایل انتخاب‌شده جایگزین می‌شوند.',
        confirmText: 'تأیید و اعمال پشتیبان',
        onConfirm: async () => {
          try {
            const res = await apiCall('/api/backup/restore', { method: 'POST', body: parsed });
            showToast(res.message || 'بازیابی انجام شد.', res.ok ? 'ok' : 'err');
            if (res.ok) refreshStatus(true);
          } catch {}
        }
      });
    } catch {
      showToast('فایل انتخاب‌شده JSON معتبر نیست.', 'err');
    } finally {
      inp.value = '';
    }
  };
  reader.readAsText(file, 'utf-8');
}

// =====================================================================
// پنل آفلاین کنترل پیامکی از راه دور (کارکرد روی گوشی حتی خارج از سالن)
// =====================================================================
const SMS_RELAY_ROWS = [
  ['فن کولر', 'کولر', 'COOL'],
  ['پمپ کولر', 'پمپ', 'PUMP'],
  ['فن اگزوز', 'اگزوز', 'EXH'],
  ['مهپاش', 'مهپاش', 'MIST'],
  ['بخاری', 'بخاری', 'HEAT'],
  ['هوای تازه', 'تازه', 'FRESH'],
  ['کولر کمکی', 'کمکی', 'AUX'],
  ['روشنایی', 'نور', 'LIGHT']
];

const SMS_AUTO_SCHEMAS = [
  {
    ch: 0, title: 'فن کولر', faCmd: 'کولر', enCmd: 'COOL',
    fields: [
      { k: 'en', fa: 'فعال', en: 'EN', lbl: 'کنترل خودکار دما', t: 'bool', def: ac => ac.enableTempControl ? '1' : '0' },
      { k: 'on', fa: 'روشن', en: 'ON', lbl: 'دمای روشن سرمایش (°)', t: 'num', step: '0.1', def: ac => Number(ac.tempMax ?? 19).toFixed(1) },
      { k: 'off', fa: 'خاموش', en: 'OFF', lbl: 'دمای خاموش سرمایش (°)', t: 'num', step: '0.1', def: ac => Number((ac.tempMax ?? 19) - (ac.tempHysteresis ?? 0.5)).toFixed(1) },
      { k: 'circ', fa: 'گردش', en: 'CIRC', lbl: 'گردش هوای دوره‌ای', t: 'bool', def: ac => ac.enableCirculationControl ? '1' : '0' },
      { k: 'con', fa: 'گروشن', en: 'CON', lbl: 'روشن گردش (دقیقه)', t: 'num', step: '1', def: ac => String(Math.max(1, Math.round((ac.cycleCircOnSec ?? 60) / 60))) },
      { k: 'coff', fa: 'گخاموش', en: 'COFF', lbl: 'خاموش گردش (دقیقه)', t: 'num', step: '1', def: ac => String(Math.max(1, Math.round((ac.cycleCircOffSec ?? 300) / 60))) }
    ]
  },
  {
    ch: 1, title: 'پمپ کولر', faCmd: 'پمپ', enCmd: 'PUMP',
    fields: [
      { k: 'cool', fa: 'سرمایش', en: 'COOL', lbl: 'پمپ در سرمایش', t: 'bool', def: ac => ac.pumpInCool !== false ? '1' : '0' },
      { k: 'heat', fa: 'گرمایش', en: 'HEAT', lbl: 'پمپ در گرمایش', t: 'bool', def: ac => ac.pumpInHeat ? '1' : '0' },
      { k: 'circ', fa: 'گردش', en: 'CIRC', lbl: 'پمپ در گردش هوا', t: 'bool', def: ac => ac.pumpInCirc ? '1' : '0' },
      { k: 'pre', fa: 'پیش', en: 'PRE', lbl: 'پیش‌خیس پوشال (ثانیه)', t: 'num', step: '1', def: ac => String(ac.pumpToFanOnDelaySec ?? 60) },
      { k: 'post', fa: 'پس', en: 'POST', lbl: 'تاخیر خاموشی پمپ (ثانیه)', t: 'num', step: '1', def: ac => String(ac.fanToPumpOffDelaySec ?? 5) }
    ]
  },
  {
    ch: 2, title: 'فن اگزوز', faCmd: 'اگزوز', enCmd: 'EXH',
    fields: [
      { k: 'en', fa: 'فعال', en: 'EN', lbl: 'تایمر دوره‌ای تخلیه', t: 'bool', def: ac => ac.enableCO2VentControl !== false ? '1' : '0' },
      { k: 'mode', fa: 'حالت', en: 'MODE', lbl: 'حالت عملکرد', t: 'sel', opts: [['0', 'فقط تایمری'], ['1', 'همگام با کولر'], ['2', 'هر دو']], def: ac => String(ac.exhaustMode ?? 2) },
      { k: 'on', fa: 'روشن', en: 'ON', lbl: 'روشن دوره‌ای (دقیقه)', t: 'num', step: '1', def: ac => String(Math.max(1, Math.round((ac.cycleVentOnSec ?? 120) / 60))) },
      { k: 'off', fa: 'خاموش', en: 'OFF', lbl: 'خاموش دوره‌ای (دقیقه)', t: 'num', step: '1', def: ac => String(Math.max(1, Math.round((ac.cycleVentOffSec ?? 600) / 60))) },
      { k: 'delay', fa: 'دیر', en: 'DELAY', lbl: 'تاخیر بعد از کولر (ثانیه)', t: 'num', step: '1', def: ac => String(ac.coolerToExhOnDelaySec ?? 15) },
      { k: 'post', fa: 'پس', en: 'POST', lbl: 'ادامه کار بعد از کولر (دقیقه)', t: 'num', step: '1', def: ac => String(Math.round((ac.exhOffDelaySec ?? 0) / 60)) },
      { k: 'dh', fa: 'شبنم', en: 'DH', lbl: 'پالس ضدشبنم', t: 'bool', def: ac => ac.exhDehumEnable !== false ? '1' : '0' },
      { k: 'hmax', fa: 'سقف', en: 'HMAX', lbl: 'سقف بحرانی رطوبت (%)', t: 'num', step: '0.5', def: ac => String(Number(ac.humidityMaxCritical ?? 95)) },
      { k: 'pulse', fa: 'پالس', en: 'PULSE', lbl: 'مدت پالس ضدشبنم (ثانیه)', t: 'num', step: '1', def: ac => String(ac.exhDehumPulseSec ?? 30) }
    ]
  },
  {
    ch: 3, title: 'مهپاش', faCmd: 'مهپاش', enCmd: 'MIST',
    fields: [
      { k: 'en', fa: 'فعال', en: 'EN', lbl: 'کنترل خودکار رطوبت', t: 'bool', def: ac => ac.enableHumidityControl !== false ? '1' : '0' },
      { k: 'mode', fa: 'حالت', en: 'MODE', lbl: 'حالت پاشش', t: 'sel', opts: [['0', 'هوشمند سنسوری'], ['1', 'فقط تایمری']], def: ac => String(ac.mistMode ?? 0) },
      { k: 'min', fa: 'پایین', en: 'MIN', lbl: 'حد پایین رطوبت (%)', t: 'num', step: '0.5', def: ac => Number(ac.humidityMin ?? 88).toFixed(1) },
      { k: 'max', fa: 'بالا', en: 'MAX', lbl: 'حد بالای رطوبت (%)', t: 'num', step: '0.5', def: ac => Number(ac.humidityMax ?? 92).toFixed(1) },
      { k: 'on', fa: 'پاشش', en: 'ON', lbl: 'مدت پاشش (ثانیه)', t: 'num', step: '1', def: ac => String(ac.mistPulseOnSec ?? 15) },
      { k: 'wait', fa: 'صبر', en: 'WAIT', lbl: 'استراحت جذب (دقیقه)', t: 'num', step: '1', def: ac => String(ac.mistPulseWaitMin ?? 3) },
      { k: 'lp', fa: 'پمپ', en: 'LP', lbl: 'قفل هنگام کار پمپ', t: 'bool', def: ac => ac.mistLockWithPump ? '1' : '0' },
      { k: 'lh', fa: 'بخاری', en: 'LH', lbl: 'قفل هنگام کار بخاری', t: 'bool', def: ac => ac.mistLockWithHeat ? '1' : '0' }
    ]
  },
  {
    ch: 4, title: 'بخاری', faCmd: 'بخاری', enCmd: 'HEAT',
    fields: [
      { k: 'on', fa: 'روشن', en: 'ON', lbl: 'دمای روشن گرمایش (°)', t: 'num', step: '0.1', def: ac => Number(ac.tempMin ?? 17).toFixed(1) },
      { k: 'off', fa: 'خاموش', en: 'OFF', lbl: 'دمای خاموش گرمایش (°)', t: 'num', step: '0.1', def: ac => { const h = ac.heatHysteresis > 0.05 ? ac.heatHysteresis : (ac.tempHysteresis ?? 0.5); return Number((ac.tempMin ?? 17) + h).toFixed(1); } },
      { k: 'diff', fa: 'اختلاف', en: 'DIFF', lbl: 'حداقل اختلاف اتاقک (°)', t: 'num', step: '0.1', def: ac => Number(ac.chamberDiffMin ?? 2).toFixed(1) },
      { k: 'step', fa: 'پله', en: 'STEP', lbl: 'اندازه هر پله (%)', t: 'num', step: '1', def: ac => String(ac.heatStepPercent ?? 10) },
      { k: 'int', fa: 'فاصله', en: 'INT', lbl: 'فاصله پله‌ها (ثانیه)', t: 'num', step: '1', def: ac => String(ac.heatStepIntervalSec ?? 180) },
      { k: 'purge', fa: 'تخلیه', en: 'PURGE', lbl: 'تخلیه گرما (دقیقه)', t: 'num', step: '1', def: ac => String(Math.round((ac.heaterPostPurgeSec ?? 120) / 60)) }
    ]
  },
  {
    ch: 5, title: 'هوای تازه', faCmd: 'تازه', enCmd: 'FRESH',
    fields: [
      { k: 'follow', fa: 'همراه', en: 'FOLLOW', lbl: 'همراهی با کولر و بخاری', t: 'bool', def: ac => ac.freshAirFollowCooler !== false ? '1' : '0' },
      { k: 'post', fa: 'پس', en: 'POST', lbl: 'تاخیر بستن بعد از کولر (دقیقه)', t: 'num', step: '1', def: ac => String(Math.round((ac.freshAirPostDelaySec ?? 60) / 60)) }
    ]
  },
  {
    ch: 6, title: 'کولر کمکی', faCmd: 'کمکی', enCmd: 'AUX',
    fields: [
      { k: 'en', fa: 'فعال', en: 'EN', lbl: 'فعال‌سازی سرمایش کمکی', t: 'bool', def: ac => ac.auxCoolEnable ? '1' : '0' },
      { k: 'off', fa: 'اختلاف', en: 'OFF', lbl: 'اختلاف بالاتر از سقف کولر (°)', t: 'num', step: '0.1', def: ac => Number(ac.auxCoolTempOffset ?? 2.5).toFixed(1) }
    ]
  },
  {
    ch: 7, title: 'روشنایی', faCmd: 'نور', enCmd: 'LIGHT',
    fields: [
      { k: 'en', fa: 'فعال', en: 'EN', lbl: 'زمان‌بندی خودکار روشنایی', t: 'bool', def: ac => ac.lightTimerEnable ? '1' : '0' },
      { k: 'on', fa: 'روشن', en: 'ON', lbl: 'ساعت روشن شدن (ساعت:دقیقه)', t: 'time', def: ac => `${String(ac.lightOnHour ?? 8).padStart(2, '0')}:${String(ac.lightOnMin ?? 0).padStart(2, '0')}` },
      { k: 'off', fa: 'خاموش', en: 'OFF', lbl: 'ساعت خاموش شدن (ساعت:دقیقه)', t: 'time', def: ac => `${String(ac.lightOffHour ?? 20).padStart(2, '0')}:${String(ac.lightOffMin ?? 0).padStart(2, '0')}` }
    ]
  }
];

function getSmsLang() {
  const saved = lsGet('mh_sms_lang', '');
  if (saved === 'fa' || saved === 'en') return saved;
  return (latestStatus && latestStatus.deviceConfig && latestStatus.deviceConfig.smsPersian === false) ? 'en' : 'fa';
}

function setSmsLang(lang) {
  lsSet('mh_sms_lang', lang === 'en' ? 'en' : 'fa');
  openOfflineSmsModal();
}

function getSmsAutoVal(ch, f) {
  const ac = (latestStatus && latestStatus.activeConfig) || null;
  let stored = {};
  try { stored = JSON.parse(lsGet('mh_sms_auto_ch_' + ch, '{}')) || {}; } catch {}
  if (stored[f.k] !== undefined && stored[f.k] !== '') return String(stored[f.k]);
  return f.def(ac || {});
}

function buildChAutoSmsText(ch, showErr = false) {
  const schema = SMS_AUTO_SCHEMAS.find(s => s.ch === ch);
  if (!schema) return '';
  const lang = getSmsLang();
  const saved = {};
  const pairs = [];
  for (const f of schema.fields) {
    const el = document.getElementById(`scfg-${ch}-${f.k}`);
    if (!el) continue;
    let v = (f.t === 'bool') ? (el.checked ? '1' : '0') : enDigits(el.value || '').trim();
    if (f.t === 'num') {
      if (v === '') continue;
      v = v.replace(/\.0+$/, '');
    }
    if (f.t === 'time' && !/^\d{1,2}:\d{2}$/.test(v)) {
      if (showErr) showToast('ساعت را با فرمت 08:00 وارد کنید.', 'err');
      return '';
    }
    saved[f.k] = v;
    const kName = (lang === 'en') ? f.en : f.fa;
    pairs.push(`${kName}=${v}`);
  }
  if (!pairs.length) return '';
  lsSet('mh_sms_auto_ch_' + ch, JSON.stringify(saved));
  return `${lang === 'en' ? schema.enCmd : schema.faCmd} ${pairs.join(' ')}`;
}

function updateChAutoSmsPreview(ch) {
  const el = document.getElementById(`scfg-prev-${ch}`);
  if (!el) return;
  const txt = buildChAutoSmsText(ch, false);
  const maxLen = (getSmsLang() === 'en') ? 155 : 70;
  el.textContent = txt ? `${txt} (${faNum(txt.length)}/${faNum(maxLen)})` : '';
}

function launchChAutoSms(ch) {
  const txt = buildChAutoSmsText(ch, true);
  if (!txt) return;
  launchSmsCmd(txt);
}

function openOfflineSmsModal() {
  const savedPhone = lsGet('mh_sim_phone', '');
  const savedGuest = lsGet('mh_guest_pass', '');
  const lang = getSmsLang();
  const isEn = (lang === 'en');
  const cmd = (fa, en) => isEn ? en : fa;
  openModal(`
    <h3>پنل آفلاین کنترل پیامکی سالن</h3>
    <p class="muted">تمام فرمان‌ها و تنظیمات خروجی‌ها را به متن ساده و قابل تایپ دستی در پیام‌رسان گوشی تبدیل می‌کند.</p>
    <div class="grid-2">
      <div class="field">
        <label>شماره سیم‌کارت داخل دستگاه</label>
        <input type="text" id="offSmsPhone" dir="ltr" value="${escHtml(savedPhone)}" placeholder="0912..." onchange="lsSet('mh_sim_phone', this.value.trim())">
      </div>
      <div class="field">
        <label>زبان متن پیامک ارسالی</label>
        <select id="offSmsLang" onchange="setSmsLang(this.value)">
          <option value="fa" ${!isEn ? 'selected' : ''}>فقط فارسی</option>
          <option value="en" ${isEn ? 'selected' : ''}>فقط انگلیسی</option>
        </select>
      </div>
    </div>
    <div class="field">
      <label>رمز مهمان پیامکی (اختیاری)</label>
      <div class="pass-wrap">
        <input type="password" id="offSmsGuest" value="${escHtml(savedGuest)}" placeholder="رمز مهمان" onchange="lsSet('mh_guest_pass', this.value)">
        <button type="button" class="btn-eye" onclick="togglePassVis('offSmsGuest', this)">${EYE_OPEN_SVG}</button>
      </div>
    </div>
    <div class="grid-2 mt-8">
      <button class="btn primary sm" onclick="launchSmsCmd('${cmd('وضعیت', 'STATUS')}')">دریافت وضعیت کامل سالن</button>
      <button class="btn outline sm" onclick="launchSmsCmd('${cmd('تایید', 'ACK')}')">تأیید و سکوت هشدار</button>
      <button class="btn outline sm" onclick="launchSmsCmd('${cmd('بازدید', 'VISIT')}')">فعال یا لغو حالت بازدید</button>
      <button class="btn outline sm" onclick="launchSmsCmd('${cmd('اعتبار', 'CREDIT')}')">استعلام اعتبار سیم‌کارت</button>
      <button class="btn ghost sm" onclick="launchSmsCmd('${cmd('وایفای روشن', 'WIFI ON')}')">روشن کردن شبکه بی‌سیم</button>
      <button class="btn ghost sm" onclick="launchSmsCmd('${cmd('وایفای خاموش', 'WIFI OFF')}')">خاموش کردن شبکه بی‌سیم</button>
      <button class="btn ghost sm" onclick="launchGuestSms()">ورود با رمز مهمان</button>
      <button class="btn danger-outline sm" onclick="launchSmsCmd('${cmd('خروج', 'EXIT')}')">خروج از دسترسی مهمان</button>
    </div>
    <div class="sub-acc-title" style="margin-top:12px;">کنترل دستی/خودکار خروجی‌ها</div>
    <div class="grid-2" style="margin-top:6px;">
      <button class="btn outline sm" onclick="launchSmsCmd('${cmd('همه خودکار', 'ALL AUTO')}')">همه خروجی‌ها خودکار</button>
      <button class="btn danger-outline sm" onclick="launchSmsCmd('${cmd('توقف سروو', 'SERVO STOP')}')">توقف اضطراری سروو</button>
    </div>
    <div class="sms-rel-list">
      ${SMS_RELAY_ROWS.map(([title, faKey, enKey]) => {
        const k = isEn ? enKey : faKey;
        return `
        <div class="sms-rel-row">
          <div class="sms-rel-lbl"><span>${title}</span></div>
          <div class="sms-rel-btns">
            <button class="btn primary sm" onclick="launchSmsCmd('${k} ${cmd('روشن', 'ON')}')">روشن</button>
            <button class="btn outline sm" onclick="launchSmsCmd('${k} ${cmd('خودکار', 'AUTO')}')">خودکار</button>
            <button class="btn danger-outline sm" onclick="launchSmsCmd('${k} ${cmd('خاموش', 'OFF')}')">خاموش</button>
          </div>
        </div>`;
      }).join('')}
    </div>
    <div class="sub-acc-title" style="margin-top:12px;">تنظیم کامل حالت خودکار خروجی‌ها با پیامک</div>
    <div class="sms-rel-list" style="max-height:280px;">
      ${SMS_AUTO_SCHEMAS.map(sc => `
        <details class="adv-details" style="background:#f8fafc;">
          <summary>${sc.title}</summary>
          <div class="grid-2" style="margin-top:6px;">
            ${sc.fields.map(f => {
              const v = getSmsAutoVal(sc.ch, f);
              if (f.t === 'bool') {
                return `<label class="switch-row" style="grid-column:1/-1;margin:0;"><span>${f.lbl}</span><input type="checkbox" id="scfg-${sc.ch}-${f.k}" class="chk" ${v === '1' ? 'checked' : ''} onchange="updateChAutoSmsPreview(${sc.ch})"></label>`;
              }
              if (f.t === 'sel') {
                return `<div class="field"><label>${f.lbl}</label><select id="scfg-${sc.ch}-${f.k}" onchange="updateChAutoSmsPreview(${sc.ch})">${f.opts.map(([ov, ot]) => `<option value="${ov}" ${v === ov ? 'selected' : ''}>${ot}</option>`).join('')}</select></div>`;
              }
              return `<div class="field"><label>${f.lbl}</label><input type="${f.t === 'time' ? 'text' : 'number'}" ${f.step ? `step="${f.step}"` : ''} id="scfg-${sc.ch}-${f.k}" dir="ltr" value="${escHtml(v)}" placeholder="${f.t === 'time' ? '08:00' : ''}" oninput="updateChAutoSmsPreview(${sc.ch})"></div>`;
            }).join('')}
          </div>
          <div id="scfg-prev-${sc.ch}" class="info-note mt-8" dir="${isEn ? 'ltr' : 'rtl'}" style="font-size:11.5px;word-break:break-word;"></div>
          <button type="button" class="btn primary sm full mt-8" onclick="launchChAutoSms(${sc.ch})">ارسال پیامک تنظیمات ${sc.title}</button>
        </details>
      `).join('')}
    </div>
    <div class="btn-row mt-8">
      <button class="btn ghost full" onclick="closeModal()">بستن</button>
    </div>
  `);
  SMS_AUTO_SCHEMAS.forEach(sc => updateChAutoSmsPreview(sc.ch));
}

function launchSmsCmd(cmdText) {
  const phEl = document.getElementById('offSmsPhone');
  const phone = enDigits(phEl ? phEl.value : lsGet('mh_sim_phone', ''));
  if (!phone) return showToast('ابتدا شماره سیم‌کارت دستگاه را وارد کنید.', 'err');
  lsSet('mh_sim_phone', phone);
  window.location.href = 'sms:' + encodeURIComponent(phone) + '?body=' + encodeURIComponent(cmdText);
}

function launchGuestSms() {
  const gp = document.getElementById('offSmsGuest').value.trim();
  if (!gp) return showToast('ابتدا رمز مهمان را در کادر بالا وارد کنید.', 'err');
  lsSet('mh_guest_pass', gp);
  launchSmsCmd(gp);
}

async function triggerRescan() {
  try {
    const res = await apiCall('/api/cmd/rescan', { method: 'POST', body: {} });
    showToast(res.message || 'اسکن مجدد انجام شد.');
    refreshStatus(false);
  } catch {}
}

function confirmSoftReset() {
  openModal(`
    <h3>راه‌اندازی مجدد دستگاه</h3>
    <p>آیا مطمئن هستید؟ دستگاه ظرف چند ثانیه مجدداً راه‌اندازی می‌شود و ارتباط موقتاً قطع خواهد شد.</p>
    <div class="btn-row">
      <button class="btn danger" onclick="executeSoftReset()">بله، راه‌اندازی مجدد</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

async function executeSoftReset() {
  closeModal();
  try {
    const res = await apiCall('/api/cmd/reset', { method: 'POST', body: {} });
    showToast(res.message || 'دستگاه در حال راه‌اندازی مجدد است...');
  } catch {}
}

function confirmFactoryReset() {
  openModal(`
    <h3>ریست فکتوری دستگاه (مرحله ۱ از ۲)</h3>
    <p>تمام تنظیمات حافظه داخلی (ایپرام / NVS شامل رمز وب‌اپ، تنظیمات وای‌فای و هات‌اسپات به نام پیش‌فرض، شماره‌های مجاز پیامک، کالیبراسیون و تنظیمات فعلی) به مقادیر کارخانه بازمی‌گردد.</p>
    <label class="confirm-chk-row mt-8">
      <input type="checkbox" class="chk" id="frWipeSdChk" checked>
      <span>حذف کامل اطلاعات روی کارت حافظه SD (تمامی دوره‌های کشت، فایل‌های اکسل، دفتر مالی، یادداشت‌ها و برنامه‌های ذخیره‌شده)</span>
    </label>
    <div class="btn-row mt-8">
      <button class="btn danger-outline" onclick="startFactoryResetStep2()">مرحله بعد: تأیید نهایی</button>
      <button class="btn ghost" onclick="closeModal()">انصراف</button>
    </div>
  `);
}

function startFactoryResetStep2() {
  const chk = document.getElementById('frWipeSdChk');
  const wipeSd = !!(chk && chk.checked);
  _twoStepDelState = {
    title: 'تأیید نهایی ریست فکتوری (مرحله ۲ از ۲)',
    step2Warn: wipeSd
      ? 'هشدار جدی: تمامی تنظیمات ایپرام (NVS) <strong>به همراه کل اطلاعات کارت SD</strong> (دوره‌ها، اکسل، مالی، یادداشت‌ها و برنامه‌ها) برای همیشه پاک شده و دستگاه ریست می‌شود.'
      : 'تنظیمات حافظه داخلی (ایپرام / NVS) به حالت پیش‌فرض کارخانه بازمی‌گردد و دستگاه ریست می‌شود (فایل‌های کارت SD حفظ می‌شوند).',
    confirmText: 'اجرای ریست فکتوری و راه‌اندازی مجدد',
    onConfirm: async () => {
      showToast('در حال اجرای ریست فکتوری و پاک‌سازی حافظه... لطفاً صبر کنید', 'ok');
      try {
        const res = await apiCall('/api/cmd/factory_reset', {
          method: 'POST',
          body: { wipeSdCard: wipeSd },
          timeoutMs: 16000
        });
        showToast(res.message || 'ریست فکتوری انجام شد؛ دستگاه ریست می‌شود...', res.ok ? 'ok' : 'err');
        if (res.ok) {
          lsDel('mh_token');
          authToken = '';
          setTimeout(() => location.reload(), 4500);
        }
      } catch (e) {
        showToast(e.message || 'خطا در اجرای ریست فکتوری', 'err');
      }
    }
  };
  advanceTwoStepDelete();
}

function openMqttPairingModal() {
  const prof = loadMqttProfile() || {};
  const canTryDirect = canAttemptDirectHttp();
  const modeNote = !isConnectedNow
    ? 'وضعیت فعلی: ارتباط با ماژول برقرار نیست'
    : (connMode === 'mqtt'
        ? 'وضعیت فعلی: متصل از طریق اینترنت (MQTT رمزگذاری‌شده)'
        : 'وضعیت فعلی: ارتباط مستقیم بدون اینترنت');

  openModal(`
    <h3>تنظیم ارتباط دوگانه (مستقیم / اینترنت MQTT)</h3>
    <div class="info-note">${escHtml(modeNote)}</div>
    <p class="muted mt-8">برای کنترل از راه دور، کد اتصال (#mh=...) کپی‌شده از تنظیمات دستگاه را اینجا بچسبانید یا مشخصات را دستی وارد کنید:</p>
    <div class="field">
      <label>چسباندن سریع کد اتصال (#mh=...)</label>
      <div class="btn-row">
        <input type="text" id="pairPasteInput" dir="ltr" placeholder="#mh=eyJkIjoi..." style="flex:1">
        <button class="btn outline sm" type="button" onclick="importPairingTokenInput()">تایید کد</button>
      </div>
    </div>
    <div class="field">
      <label>نشانی وب‌سوکت کارگزار (WSS)</label>
      <input type="text" id="pairWsUrl" dir="ltr" value="${escHtml(prof.wsUrl || DEFAULT_MQTT_WS_URL)}">
    </div>
    <div class="grid-2">
      <div class="field">
        <label>شناسه دستگاه (Device ID)</label>
        <input type="text" id="pairDevId" dir="ltr" value="${escHtml(prof.deviceId || '')}" placeholder="mh_xxxxxx">
      </div>
      <div class="field">
        <label>کلید AES-128 (۳۲ کاراکتر Hex)</label>
        <input type="text" id="pairKeyHex" dir="ltr" value="${escHtml(prof.aesKeyHex || '')}" placeholder="32 hex chars">
      </div>
    </div>
    <div class="grid-2">
      <div class="field">
        <label>نام کاربری کارگزار (اختیاری)</label>
        <input type="text" id="pairUser" dir="ltr" value="${escHtml(prof.username || '')}">
      </div>
      <div class="field">
        <label>رمز کارگزار (اختیاری)</label>
        <input type="password" id="pairPass" dir="ltr" value="${escHtml(prof.password || '')}">
      </div>
    </div>
    <div class="grid-2">
      <div class="field">
        <label>پیشوند تاپیک (Topic Prefix)</label>
        <input type="text" id="pairPrefix" dir="ltr" value="${escHtml(prof.topicPrefix || '')}" placeholder="خالی = mh">
      </div>
      <div class="field">
        <label>Client ID وب/گوشی (اختیاری)</label>
        <input type="text" id="pairWebCid" dir="ltr" value="${escHtml(prof.webClientId || '')}" placeholder="خالی = تصادفی">
      </div>
    </div>
    <div class="btn-row mt-8">
      <button class="btn primary" onclick="connectMqttFromPairingModal()">اتصال از طریق اینترنت (MQTT)</button>
      ${canTryDirect ? '<button class="btn outline" onclick="switchToDirectMode()">اتصال مستقیم محلی</button>' : ''}
      <button class="btn ghost" onclick="closeModal()">بستن</button>
    </div>
  `);
}

function importPairingTokenInput() {
  const raw = document.getElementById('pairPasteInput').value;
  try {
    const prof = decodePairingToken(raw);
    if (!prof) return showToast('کد اتصال واردشده معتبر نیست.', 'err');
    document.getElementById('pairWsUrl').value = prof.wsUrl;
    document.getElementById('pairDevId').value = prof.deviceId;
    document.getElementById('pairKeyHex').value = prof.aesKeyHex;
    document.getElementById('pairUser').value = prof.username || '';
    document.getElementById('pairPass').value = prof.password || '';
    document.getElementById('pairPrefix').value = prof.topicPrefix || '';
    document.getElementById('pairWebCid').value = prof.webClientId || '';
    showToast('مشخصات اتصال استخراج شد؛ روی دکمه اتصال کلیک کنید.', 'ok');
  } catch {
    showToast('کد اتصال نامعتبر است.', 'err');
  }
}

function connectMqttFromPairingModal() {
  const wsUrl = document.getElementById('pairWsUrl').value.trim() || DEFAULT_MQTT_WS_URL;
  const deviceId = document.getElementById('pairDevId').value.trim();
  const aesKeyHex = document.getElementById('pairKeyHex').value.trim().toLowerCase();
  const username = document.getElementById('pairUser').value.trim();
  const password = document.getElementById('pairPass').value;
  const topicPrefix = normalizeTopicPrefixJs(document.getElementById('pairPrefix').value);
  const webClientId = document.getElementById('pairWebCid').value.trim();
  if (!deviceId || !/^[A-Za-z0-9_-]{3,23}$/.test(deviceId)) {
    return showToast('شناسه دستگاه معتبر نیست.', 'err');
  }
  if (webClientId && !/^[A-Za-z0-9_-]{2,26}$/.test(webClientId)) {
    return showToast('Client ID وب معتبر نیست.', 'err');
  }
  if (!/^[0-9a-f]{32}$/.test(aesKeyHex)) {
    return showToast('کلید AES باید دقیقاً ۳۲ کاراکتر Hex باشد.', 'err');
  }
  const existing = loadMqttProfile() || {};
  const prof = {
    wsUrl,
    brokerHost: (/mqttcloud\.ir/i.test(wsUrl) ? DEFAULT_MQTT_HOST : (existing.brokerHost || DEFAULT_MQTT_HOST)),
    brokerPort: existing.brokerPort || DEFAULT_MQTT_PORT,
    deviceId,
    aesKeyHex,
    username,
    password,
    topicPrefix,
    webClientId,
    pwaBaseUrl: existing.pwaBaseUrl || DEFAULT_PWA_BASE_URL
  };
  saveMqttProfileLocal(prof);
  closeModal();
  if (appConnPref === 'direct') {
    appConnPref = 'auto';
    try { localStorage.setItem('mh_conn_pref', 'auto'); } catch {}
    renderAppConnPrefBar();
  }
  startMqttTransport(prof);
  startDashboardLoop();
}

function switchToDirectMode() {
  stopMqttTransport();
  connMode = 'direct';
  pollFailCount = 0;
  closeModal();
  updateConnModeBadge();
  reconnectNow(false);
}

window.addEventListener('DOMContentLoaded', initAuthAndStart);
