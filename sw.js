const CACHE_NAME = 'mushroom-ctrl-v25';
const SHELL_ASSETS = ['./', 'style.css', 'mqtt_bridge.js', 'app.js', 'manifest.json', 'icon.svg'];

self.addEventListener('install', event => {
  self.skipWaiting();
  event.waitUntil(
    caches.open(CACHE_NAME).then(cache =>
      cache.addAll(SHELL_ASSETS.map(u => new Request(u, { cache: 'reload' })))
    ).catch(() => {})
  );
});

self.addEventListener('activate', event => {
  event.waitUntil(
    caches.keys().then(keys =>
      Promise.all(keys.filter(k => k !== CACHE_NAME).map(k => caches.delete(k)))
    ).then(() => self.clients.claim())
  );
});

self.addEventListener('fetch', event => {
  const url = new URL(event.request.url);
  if (url.pathname.startsWith('/api/')) {
    return; // داده‌های زنده هیچ‌گاه کش نمی‌شوند
  }
  const h = url.hostname || '';
  const isLocal = /^192\.168\.|^10\.|^172\.(1[6-9]|2\d|3[01])\.|^localhost$|^127\.0\.0\.1$/.test(h);
  const netTimeoutMs = isLocal ? 2500 : 9000;
  event.respondWith(
    (async () => {
      try {
        if (typeof self.navigator !== 'undefined' && self.navigator.onLine === false) {
          throw new Error('offline');
        }
        const ctrl = new AbortController();
        const tid = setTimeout(() => ctrl.abort(), netTimeoutMs);
        const netRes = await fetch(event.request, { cache: 'no-store', signal: ctrl.signal });
        clearTimeout(tid);
        if (netRes && netRes.ok) {
          const clone = netRes.clone();
          caches.open(CACHE_NAME).then(c => c.put(event.request, clone)).catch(() => {});
        }
        return netRes;
      } catch {
        const cached = await caches.match(event.request);
        if (cached) return cached;
        if (event.request.mode === 'navigate') {
          const root = await caches.match('./') || await caches.match('/');
          if (root) return root;
        }
        return new Response('آفلاین', { status: 503 });
      }
    })()
  );
});
