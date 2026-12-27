import http from 'node:http';
import dns from 'node:dns';
import net from 'node:net';
import crypto from 'node:crypto';
import zlib from 'node:zlib';
import { promisify } from 'node:util';
import { Readable } from 'node:stream';
import { pipeline } from 'node:stream/promises';
import * as cheerio from 'cheerio';
import { init, parse } from 'es-module-lexer';
await init;
import { CookieJar } from 'tough-cookie';
import { Agent, fetch as upstreamFetch } from 'undici';

const PORT = process.env.PORT || 8080;
const HOST = process.env.HOST || '127.0.0.1'; // only this machine; a tunnel or Caddy reaches it
const AUTH_USER = process.env.AUTH_USER || '';
const AUTH_PASS = process.env.AUTH_PASS || '';
const ALLOW_PRIVATE = process.env.ALLOW_PRIVATE === '1'; // only for local testing

if (!['127.0.0.1', 'localhost', '::1'].includes(HOST) && !(AUTH_USER && AUTH_PASS)) {
  console.error('Refusing to listen publicly: set AUTH_USER and AUTH_PASS first.');
  process.exit(1);
}

const AUTH_ON = Boolean(AUTH_USER && AUTH_PASS);
// scrypt is deliberately slow, so a leaked cookie is expensive to brute-force back into the password.
const SECRET = crypto.scryptSync(`${AUTH_USER}:${AUTH_PASS}`, 'relay', 32);
const sign = (exp) => crypto.createHmac('sha256', SECRET).update(String(exp)).digest('hex');
const hash = (s) => crypto.createHash('sha256').update(s).digest();
const failures = new Map(); // ip -> times of recent failed sign-ins
const WEEK30 = 30 * 24 * 3600;
const MAX_BODY = 25 * 1024 * 1024; // largest upload accepted
const MAX_REWRITE = 10 * 1024 * 1024; // largest HTML or CSS file rewritten
const MAX_JARS = 500;

// A signed cookie proves you signed in. It is derived from your password, so it survives restarts.
function authorized(req) {
  if (!AUTH_ON) return true;
  const m = /(?:^|;\s*)__pxauth=(\d+)\.([a-f0-9]{64})/.exec(req.headers.cookie || '');
  if (!m || Number(m[1]) < Date.now()) return false;
  return crypto.timingSafeEqual(Buffer.from(sign(m[1])), Buffer.from(m[2]));
}

function loginPage(msg) {
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Inbox</title>
<style>
:root{--bg:#fff;--ink:#202124;--line:#dadce0;--accent:#1a73e8;--onacc:#fff;color-scheme:light}
@media (prefers-color-scheme:dark){:root{--bg:#202124;--ink:#e8eaed;--line:#4a4c50;--accent:#8ab4f8;--onacc:#202124;color-scheme:dark}}
body{margin:0;min-height:100vh;display:grid;place-items:center;background:var(--bg);color:var(--ink);font:15px system-ui,-apple-system,"Segoe UI",sans-serif;padding:20px}
form{width:min(340px,100%);display:grid;gap:12px}
h1{margin:0 0 4px;font-size:24px;font-weight:600}
input{height:42px;border:1px solid var(--line);border-radius:8px;background:transparent;color:inherit;font:inherit;padding:0 12px}
input:focus{outline:2px solid var(--accent);border-color:transparent}
button{height:42px;border:0;border-radius:21px;background:var(--accent);color:var(--onacc);font:inherit;font-weight:600;cursor:pointer}
p{margin:0;color:#d93025}
</style></head><body>
<form method="post" action="/login"><h1>Sign in</h1>${msg ? `<p>${msg}</p>` : ''}
<input name="user" placeholder="Username" autocomplete="username" autofocus aria-label="Username">
<input name="pass" type="password" placeholder="Password" autocomplete="current-password" aria-label="Password">
<button type="submit">Sign in</button></form></body></html>`;
}

async function login(req, res) {
  const send = (status, msg) => { res.writeHead(status, { 'content-type': 'text/html; charset=utf-8' }); res.end(loginPage(msg)); };
  if (req.method !== 'POST') return send(200, '');
  // Trust X-Forwarded-For only from a local Caddy or tunnel, and only the entry it appended (the last).
  const local = ['127.0.0.1', '::1', '::ffff:127.0.0.1'].includes(req.socket.remoteAddress);
  const ip = (local && req.headers['x-forwarded-for']?.split(',').pop().trim()) || req.socket.remoteAddress;
  const now = Date.now();
  const recent = (failures.get(ip) || []).filter((t) => now - t < 10 * 60 * 1000);
  if (recent.length >= 8) return send(429, 'Too many attempts. Try again in a few minutes.');
  let raw = '';
  for await (const c of req) { raw += c; if (raw.length > 4096) return send(413, 'Request too large.'); }
  const f = new URLSearchParams(raw);
  if (!crypto.timingSafeEqual(hash(`${f.get('user') || ''}:${f.get('pass') || ''}`), hash(`${AUTH_USER}:${AUTH_PASS}`))) {
    if (failures.size > 5000) failures.clear();
    recent.push(now);
    failures.set(ip, recent);
    return send(401, 'Wrong username or password.');
  }
  failures.delete(ip);
  const exp = now + WEEK30 * 1000;
  const secure = req.headers['x-forwarded-proto'] === 'https' ? '; Secure' : '';
  res.writeHead(302, { Location: '/', 'Set-Cookie': `__pxauth=${exp}.${sign(exp)}; Path=/; HttpOnly; SameSite=Lax; Max-Age=${WEEK30}${secure}` });
  res.end();
}
const PATH = '/proxy';
const PREFIX = `${PATH}?url=`;
const SKIP = /^(#|data:|javascript:|mailto:|tel:|blob:|about:)/i;
const jars = new Map(); // session id -> CookieJar (in memory)

// ---------- browser shell (tabs, themes, address bar, tab disguise) ----------
const LANDING = String.raw`<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Inbox</title>
<link rel="icon" id="fav" href="data:,">
<script>try{var p=localStorage.getItem('relay-theme')||'auto';document.documentElement.setAttribute('data-theme',p==='auto'?(matchMedia('(prefers-color-scheme: dark)').matches?'night':'daylight'):p)}catch(e){}</script>
<style>
:root,[data-theme=daylight]{--font:system-ui,-apple-system,"Segoe UI",Roboto,"Helvetica Neue",sans-serif;--display:var(--font);color-scheme:light;--strip:#dee1e6;--bar:#fff;--ink:#202124;--muted:#5f6368;--pill:#f1f3f4;--line:#dadce0;--accent:#1a73e8;--onacc:#fff}
[data-theme=night]{color-scheme:dark;--strip:#1e1f22;--bar:#2b2d31;--ink:#e8eaed;--muted:#a0a4ab;--pill:#1e1f22;--line:#43464c;--accent:#8ab4f8;--onacc:#1e1f22}
[data-theme=paper]{--display:ui-serif,"Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif;--strip:#e6dfd0;--bar:#f6f1e6;--ink:#2b2620;--muted:#5e564b;--pill:#ece5d6;--line:#cfc6b3;--accent:#9b2c1f;--onacc:#f6f1e6}
[data-theme=sage]{--display:ui-serif,Georgia,serif;--strip:#d5ddd2;--bar:#f1f4ef;--ink:#1f2a22;--muted:#4f5d52;--pill:#e4eae1;--line:#bcc8b9;--accent:#2f6b3f;--onacc:#f1f4ef}
[data-theme=dusk]{color-scheme:dark;--strip:#131a26;--bar:#1c2536;--ink:#e6ebf5;--muted:#9aa6bd;--pill:#131a26;--line:#34425c;--accent:#f0b35a;--onacc:#131a26}
[data-theme=terminal]{color-scheme:dark;--font:ui-monospace,"SF Mono",Menlo,Consolas,monospace;--display:var(--font);--strip:#050805;--bar:#0c110c;--ink:#c8f0c8;--muted:#7fae7f;--pill:#050805;--line:#1f3a1f;--accent:#39d65f;--onacc:#050805}
[data-theme=ocean]{color-scheme:light;--strip:#cfe3ee;--bar:#f2f9fc;--ink:#0f2b3a;--muted:#456474;--pill:#e1eff6;--line:#b7d2e0;--accent:#00679a;--onacc:#ffffff}
[data-theme=sakura]{color-scheme:light;--strip:#f3d9e1;--bar:#fff6f8;--ink:#3a1f2a;--muted:#77505e;--pill:#fbe7ec;--line:#e8c1cd;--accent:#b0325f;--onacc:#ffffff}
[data-theme=latte]{color-scheme:light;--strip:#ddcdbb;--bar:#f7efe5;--ink:#33261c;--muted:#6b5747;--pill:#ebdfd0;--line:#cdb9a3;--accent:#8a4b22;--onacc:#ffffff}
[data-theme=midnight]{color-scheme:dark;--strip:#000000;--bar:#0a0a0c;--ink:#ededf0;--muted:#9a9aa3;--pill:#17171b;--line:#2c2c33;--accent:#a78bfa;--onacc:#0a0a0c}
[data-theme=forest]{color-scheme:dark;--strip:#0f1a14;--bar:#17261d;--ink:#e3f0e6;--muted:#93b09d;--pill:#0f1a14;--line:#2e4a39;--accent:#8fd36a;--onacc:#0f1a14}
[data-theme=synthwave]{color-scheme:dark;--strip:#160a28;--bar:#22103a;--ink:#f6e9ff;--muted:#b49ccf;--pill:#160a28;--line:#48286e;--accent:#ff5fc8;--onacc:#160a28}
[data-theme=crimson]{color-scheme:dark;--strip:#180a0c;--bar:#251114;--ink:#fbeaea;--muted:#c09a9d;--pill:#180a0c;--line:#4d252b;--accent:#ff6b6b;--onacc:#180a0c}
*{box-sizing:border-box}
html,body{height:100%;margin:0}
body{display:flex;flex-direction:column;background:var(--bar);color:var(--ink);font:14px/1.4 var(--font);transition:background-color .2s,color .2s}
button,input,select{font:inherit;color:inherit}
:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.i{width:18px;height:18px;fill:none;stroke:currentColor;stroke-width:2;stroke-linecap:round;stroke-linejoin:round;flex:none}
#strip{display:flex;align-items:flex-end;gap:2px;flex:none;padding:8px 8px 0;background:var(--strip);overflow-x:auto;scrollbar-width:none;transition:background-color .2s}
.tab{position:relative;display:flex;align-items:center;gap:8px;flex:0 1 220px;min-width:96px;height:36px;padding:0 6px 0 10px;border-radius:10px 10px 0 0;color:var(--muted);cursor:pointer;animation:tin .18s ease-out;transition:background-color .15s,color .15s,opacity .12s}
.tab:hover{background:color-mix(in srgb,var(--bar) 50%,transparent)}
.tab.on{background:var(--bar);color:var(--ink);box-shadow:inset 0 2px 0 var(--accent)}
.tab:not(.on)+.tab:not(.on)::before{content:"";position:absolute;left:-2px;top:10px;bottom:10px;width:1px;background:var(--line)}
.tab.out{opacity:0}
@keyframes tin{from{opacity:0;transform:translateY(5px)}}
.fi{position:relative;display:grid;place-items:center;width:16px;height:16px;flex:none;border-radius:4px;background:var(--pill);overflow:hidden}
.fi b{font:700 10px/1 var(--font);color:var(--muted)}
.fi img{position:absolute;inset:0;width:16px;height:16px;opacity:0}
.fi.ok img{opacity:1}
.t{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.x{display:grid;place-items:center;width:24px;height:24px;border:0;border-radius:50%;background:transparent;cursor:pointer;opacity:.75}
.x:hover{background:var(--line);opacity:1}
.x .i{width:12px;height:12px}
.nav{display:grid;place-items:center;width:36px;height:36px;border:0;border-radius:50%;background:transparent;cursor:pointer;transition:background-color .15s}
.nav:hover{background:var(--pill)}
.nav:disabled{opacity:.4;cursor:default}
.nav:disabled:hover{background:transparent}
#pin.on{color:var(--accent)}
#pin.on .i{fill:currentColor}
#plus{width:32px;height:32px;margin-bottom:2px;flex:none;color:var(--muted)}
#plus:hover{background:color-mix(in srgb,var(--bar) 50%,transparent)}
#bar{position:relative;display:flex;align-items:center;gap:4px;flex:none;padding:6px 10px;background:var(--bar);border-bottom:1px solid var(--line);transition:background-color .2s}
#addr{flex:1;min-width:0;height:36px;margin:0 4px;padding:0 16px;border:2px solid transparent;border-radius:18px;background:var(--pill);outline:0;transition:border-color .15s,background-color .15s}
#addr:focus{border-color:var(--accent);background:var(--bar)}
#prog{position:absolute;left:0;right:0;bottom:-1px;height:2px;background:var(--accent);transform:scaleX(0);transform-origin:left;opacity:0}
#prog.on{opacity:1;animation:prog 1.1s ease-in-out infinite}
@keyframes prog{0%{transform:scaleX(0)}70%{transform:scaleX(.85)}100%{transform:scaleX(1);opacity:.2}}
#view{position:relative;flex:1;min-height:0}
iframe{position:absolute;inset:0;width:100%;height:100%;border:0;background:#fff}
#home{position:absolute;inset:0;display:none;flex-direction:column;align-items:center;justify-content:center;gap:22px;padding:24px 24px 12vh;background-color:var(--bar);background-size:32px 32px;background-position:center}
#home{background-image:linear-gradient(color-mix(in srgb,var(--line) 60%,transparent) 1px,transparent 1px),linear-gradient(90deg,color-mix(in srgb,var(--line) 60%,transparent) 1px,transparent 1px)}
#home>*{animation:rise .35s ease-out both}
#home>:nth-child(2){animation-delay:.06s}
#home>:nth-child(3){animation-delay:.12s}
#home>:nth-child(4){animation-delay:.18s}
@keyframes rise{from{opacity:0;transform:translateY(8px)}}
#home h1{margin:0;font:600 clamp(2.4rem,9vw,4.2rem)/1 var(--display);letter-spacing:-.035em}
.sb{position:relative;width:min(600px,100%)}
.sb .i{position:absolute;left:18px;top:16px;color:var(--muted)}
#q{width:100%;height:50px;padding:0 22px 0 50px;border:1px solid var(--line);border-radius:25px;background:var(--bar);font-size:16px;outline:0;box-shadow:0 1px 3px color-mix(in srgb,var(--ink) 14%,transparent);transition:box-shadow .15s,border-color .15s}
#q:hover{box-shadow:0 2px 8px color-mix(in srgb,var(--ink) 18%,transparent)}
#q:focus{border-color:var(--accent);box-shadow:0 0 0 3px color-mix(in srgb,var(--accent) 25%,transparent)}
#eng{margin:0;color:var(--muted);font-size:13px}
.pins{display:grid;grid-template-columns:repeat(auto-fill,minmax(96px,1fr));gap:6px;width:min(600px,100%)}
.pins:empty{display:none}
.pin{position:relative}
.pb{display:grid;justify-items:center;gap:8px;width:100%;padding:14px 8px 10px;border:0;border-radius:14px;background:transparent;cursor:pointer;transition:background-color .15s}
.pb:hover{background:var(--pill)}
.pb span:last-child{max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;font-size:13px}
.pb .fi{width:44px;height:44px;border-radius:50%}
.pb .fi b{font-size:17px}
.pb .fi img{inset:10px;width:24px;height:24px}
.pin .x{position:absolute;top:4px;right:4px;opacity:0}
.pin:hover .x,.pin:focus-within .x{opacity:.75}
.pin .x:hover{opacity:1}
dialog{width:min(660px,94vw);max-height:90vh;overflow:auto;padding:0;border:1px solid var(--line);border-radius:14px;background:var(--bar);color:var(--ink);box-shadow:0 12px 40px rgba(0,0,0,.3)}
dialog[open]{animation:pop .2s ease-out}
dialog::backdrop{background:rgba(0,0,0,.45);animation:fade .2s ease-out}
@keyframes pop{from{opacity:0;transform:translateY(8px) scale(.98)}}
@keyframes fade{from{opacity:0}}
.dh{display:flex;align-items:center;justify-content:space-between;padding:12px 12px 12px 20px;border-bottom:1px solid var(--line)}
.dh h2{margin:0;font:600 20px/1.2 var(--display)}
.db{display:grid;grid-template-columns:190px minmax(0,1fr);gap:20px;align-content:start;min-height:420px;padding:16px 20px 20px}
.sec h3{margin:0 0 12px;font:600 12px/1 var(--font);letter-spacing:.08em;text-transform:uppercase;color:var(--muted)}
@media (max-width:640px){.db{grid-template-columns:minmax(0,1fr)}}
.row{display:flex;align-items:center;justify-content:space-between;gap:12px;min-height:46px}
.row>span:last-child{display:flex}
.row input[type=range]{width:150px;accent-color:var(--accent)}
.row input[type=color]{width:48px;height:30px;padding:0;border:1px solid var(--line);border-radius:6px;background:transparent;cursor:pointer}
.note{margin:10px 0 0;color:var(--muted);font-size:13px}
#full.on{color:var(--accent)}
#fps{position:fixed;inset:auto;margin:0;padding:.25em .5em;border:0;border-radius:.4em;overflow:visible;background:transparent;white-space:nowrap;cursor:move;touch-action:none;user-select:none;-webkit-user-select:none;font:700 16px/1.2 ui-monospace,Menlo,Consolas,monospace;font-variant-numeric:tabular-nums}
#fps.bg{background:rgba(0,0,0,.72)}
#fps[data-pos=tl]{top:8px;left:8px}#fps[data-pos=tr]{top:8px;right:8px}#fps[data-pos=bl]{bottom:8px;left:8px}#fps[data-pos=br]{bottom:8px;right:8px}
/* Custom wallpaper: the start page and the settings preview share these layers. */
.wp{overflow:hidden;background:#000}
.wp img{position:absolute;width:100%;height:100%;object-fit:cover}
.wp span{position:absolute;inset:0;background:#000}
#wall{position:absolute;inset:0}
#wallbox{position:relative;aspect-ratio:16/9;margin-bottom:8px;border-radius:10px}
#wall[hidden],#wallbox[hidden]{display:none}
#view.walled #home{background:transparent;color:#fff;text-shadow:0 1px 4px rgba(0,0,0,.8)}
#view.walled #eng{color:#fff}
#view.walled #q{color:var(--ink);text-shadow:none}
#view.walled .pb:hover{background:rgba(255,255,255,.18)}
/* Branched menu, Glide select and Squish switch: plain-JS versions of the React Bits components, in theme colours. */
.branched-menu{position:relative;display:flex;flex-direction:column;align-self:start;padding-left:14px;letter-spacing:-.015em;line-height:1.2}
.branched-menu::before{content:"";position:absolute;top:8px;bottom:0;left:0;width:2px;border-radius:1px;background:linear-gradient(var(--line) 66%,transparent)}
.branched-menu__marker{position:absolute;left:0;top:0;z-index:1;width:2px;height:16px;border-radius:1px;background:var(--accent);opacity:0;transition:top .22s cubic-bezier(.23,1,.32,1),opacity .15s}
.branched-menu__marker[data-on]{opacity:1}
.branched-menu__head,.branched-menu__item{border:0;background:none;margin:0;text-align:left;cursor:pointer;color:var(--muted);transition:color .2s}
.branched-menu__head{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:9px 0;border-radius:6px;font-size:15px;font-weight:500}
.branched-menu__head .i{width:16px;height:16px;opacity:.6}
.branched-menu__section[data-open] .branched-menu__head{color:var(--ink)}
.branched-menu__section[data-open] .branched-menu__head .i{transform:rotate(180deg)}
.branched-menu__body{display:grid;grid-template-rows:0fr;transition:grid-template-rows .3s cubic-bezier(.23,1,.32,1)}
.branched-menu__section[data-open] .branched-menu__body{grid-template-rows:1fr}
.branched-menu__fold{min-height:0;overflow:hidden}
.branched-menu__tree{position:relative;padding:6px 0}
.branched-menu__lines{position:absolute;top:0;left:0;overflow:visible;pointer-events:none;fill:none;stroke-width:1.5;stroke-linecap:round}
.branched-menu__base{stroke:var(--line)}
.branched-menu__reach{stroke:var(--accent);transition:stroke-dashoffset .4s cubic-bezier(.23,1,.32,1)}
.branched-menu__item{position:relative;display:flex;align-items:center;gap:8px;width:100%;height:36px;padding:0 8px 0 48px;border-radius:8px;white-space:nowrap}
.branched-menu__item .i{width:16px;height:16px}
.branched-menu__item::before{content:"";position:absolute;inset:1px 0 1px 40px;border-radius:8px;background:currentColor;opacity:0;transition:opacity .15s}
.branched-menu__item:hover::before{opacity:.06}
.branched-menu__item:hover,.branched-menu__head:hover{color:var(--ink)}
.branched-menu__item[data-active]{color:var(--accent);font-weight:600}
.branched-menu__item[data-active]::before{opacity:.1}
.glide-select{position:relative;display:inline-block}
.glide-select__trigger{display:inline-flex;align-items:center;justify-content:space-between;gap:8px;min-width:150px;height:38px;padding:0 12px 0 14px;border:1px solid var(--line);border-radius:12px;background:var(--pill);font-size:13px;font-weight:500;cursor:pointer;transition:transform .16s}
.glide-select__trigger:active{transform:scale(.97)}
.glide-select__trigger .i{width:15px;height:15px;color:var(--muted);transition:transform .2s}
.glide-select__trigger[aria-expanded=true] .i{transform:rotate(180deg)}
.glide-select__menu{position:absolute;z-index:20;right:0;width:200px;min-width:100%;padding:4px;border:1px solid var(--line);border-radius:12px;background:var(--bar);box-shadow:0 8px 24px -6px rgba(0,0,0,.3);opacity:0;transform:scale(.95);transition:opacity .18s,transform .18s cubic-bezier(.23,1,.32,1)}
.glide-select__menu[data-state=open]{opacity:1;transform:none}
.glide-select__menu[data-state=closed]{pointer-events:none;transition-duration:.12s}
.glide-select__menu[data-side=bottom]{top:calc(100% + 6px);transform-origin:top right}
.glide-select__menu[data-side=top]{bottom:calc(100% + 6px);transform-origin:bottom right}
.glide-select__list{position:relative;display:grid;gap:1px;max-height:250px;overflow:auto}
.glide-select__pill{position:absolute;top:0;left:0;right:0;height:34px;border-radius:8px;background:var(--pill);transition:transform .22s cubic-bezier(.23,1,.32,1)}
.glide-select__option{position:relative;display:flex;align-items:center;gap:8px;height:34px;padding:0 8px 0 10px;font-size:13px;font-weight:500;cursor:pointer}
.glide-select__name{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.glide-select__option .i{width:15px;height:15px;color:var(--accent);visibility:hidden}
.glide-select__option[aria-selected=true] .i{visibility:visible}
.squish-switch{position:relative;display:inline-block;margin:0;padding:0;border:0;background:none;cursor:pointer;touch-action:pan-y;user-select:none;-webkit-tap-highlight-color:transparent}
.squish-switch::after{content:"";position:absolute;inset:-8px}
.squish-switch__track{position:relative;display:block;width:52px;height:28px;border-radius:14px;background:var(--line);box-shadow:inset 0 1px 3px rgba(0,0,0,.16);transition:background-color .32s}
.squish-switch__thumb{position:absolute;top:3px;left:0;width:22px;height:22px;border-radius:11px;background:#fff;box-shadow:0 1px 2px rgba(0,0,0,.2),0 3px 6px -2px rgba(0,0,0,.3);transition:background-color .32s}
.squish-switch[data-on] .squish-switch__track{background:var(--accent)}
.squish-switch[data-on] .squish-switch__thumb{background:var(--onacc)}
.themes{display:grid;grid-template-columns:repeat(auto-fill,minmax(92px,1fr));gap:8px}
.swb{display:grid;gap:6px;justify-items:center;padding:6px;border:2px solid transparent;border-radius:12px;background:transparent;cursor:pointer}
.swb:hover{background:var(--pill)}
.swb[aria-checked=true]{border-color:var(--accent)}
.sw{position:relative;display:block;width:100%;height:46px;border:1px solid var(--line);border-radius:8px;background:var(--bar) linear-gradient(var(--muted),var(--muted)) 40px 33px/22px 3px no-repeat;overflow:hidden}
.sw::before{content:"";position:absolute;inset:0 0 auto;height:15px;background:var(--strip)}
.sw::after{content:"";position:absolute;left:8px;bottom:8px;width:26px;height:8px;border-radius:4px;background:var(--accent)}
.fld{display:block;width:100%;height:40px;padding:0 12px;border:1px solid var(--line);border-radius:8px;background:var(--pill)}
input[type=file].fld{height:auto;padding:8px 12px}
details{margin-top:12px}
summary{cursor:pointer;color:var(--accent);font-weight:600}
.lab{display:block;margin-top:12px}
.lab .fld{margin-top:6px}
.prev{display:flex;align-items:center;justify-content:space-between;margin-top:12px}
.btn{height:38px;padding:0 16px;border:1px solid var(--line);border-radius:19px;background:transparent;cursor:pointer}
.btn:hover{background:var(--pill)}
.btn.pri{border-color:var(--accent);background:var(--accent);color:var(--onacc)}
.crow{display:flex;align-items:center;gap:10px;margin-top:10px}
.crow span{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
@media (min-width:641px){[data-density=compact] .tab{height:32px}[data-density=compact] .nav{width:32px;height:32px}[data-density=compact] #plus{width:28px;height:28px}[data-density=compact] #addr{height:32px}[data-density=compact] #bar{padding:3px 8px}}
@media (max-width:640px){.nav{width:44px;height:44px}#addr{height:44px}.tab{flex-basis:160px;min-width:84px;height:40px}}
@media (prefers-reduced-motion:reduce){*,::before,::after{animation-duration:.01ms!important;animation-iteration-count:1!important;transition-duration:.01ms!important}}
</style></head>
<body>
<svg width="0" height="0" style="position:absolute" aria-hidden="true"><defs>
<symbol id="i-back" viewBox="0 0 24 24"><path d="M15 5l-7 7 7 7"/></symbol>
<symbol id="i-fwd" viewBox="0 0 24 24"><path d="M9 5l7 7-7 7"/></symbol>
<symbol id="i-rel" viewBox="0 0 24 24"><path d="M20 12a8 8 0 1 1-2.5-5.8M20 4v5h-5"/></symbol>
<symbol id="i-plus" viewBox="0 0 24 24"><path d="M12 5v14M5 12h14"/></symbol>
<symbol id="i-x" viewBox="0 0 24 24"><path d="M6 6l12 12M18 6L6 18"/></symbol>
<symbol id="i-set" viewBox="0 0 24 24"><path d="M4 7h9M19 7h1M4 17h1M11 17h9"/><circle cx="16" cy="7" r="2.5"/><circle cx="8" cy="17" r="2.5"/></symbol>
<symbol id="i-search" viewBox="0 0 24 24"><circle cx="11" cy="11" r="6.5"/><path d="M16 16l4.5 4.5"/></symbol>
<symbol id="i-pin" viewBox="0 0 24 24"><path d="M7 4h10v16l-5-4-5 4z"/></symbol>
<symbol id="i-full" viewBox="0 0 24 24"><path d="M4 9V4h5M15 4h5v5M20 15v5h-5M9 20H4v-5"/></symbol>
<symbol id="i-theme" viewBox="0 0 24 24"><circle cx="12" cy="12" r="8"/><path d="M12 4v16"/></symbol>
<symbol id="i-layout" viewBox="0 0 24 24"><rect x="4" y="5" width="16" height="14" rx="2"/><path d="M4 10h16"/></symbol>
<symbol id="i-tabs" viewBox="0 0 24 24"><path d="M3 19V7h7l2 3h9v9z"/></symbol>
<symbol id="i-image" viewBox="0 0 24 24"><rect x="4" y="5" width="16" height="14" rx="2"/><path d="M4 17l5-5 4 4 3-3 4 4"/></symbol>
<symbol id="i-gauge" viewBox="0 0 24 24"><path d="M4 17a8 8 0 1 1 16 0M12 17l4-5"/></symbol>
<symbol id="i-down" viewBox="0 0 24 24"><path d="M6 9l6 6 6-6"/></symbol>
<symbol id="i-check" viewBox="0 0 24 24"><path d="M5 12l5 5 9-10"/></symbol>
</defs></svg>
<div id="strip" role="tablist" aria-label="Tabs"><button id="plus" class="nav" title="New tab" aria-label="New tab"><svg class="i"><use href="#i-plus"/></svg></button></div>
<div id="bar">
<button class="nav" id="back" title="Back" aria-label="Back"><svg class="i"><use href="#i-back"/></svg></button>
<button class="nav" id="fwd" title="Forward" aria-label="Forward"><svg class="i"><use href="#i-fwd"/></svg></button>
<button class="nav" id="rel" title="Reload" aria-label="Reload"><svg class="i"><use href="#i-rel"/></svg></button>
<input id="addr" placeholder="Search or enter a web address" autocomplete="off" aria-label="Address">
<button class="nav" id="pin" title="Pin this page to the start page" aria-label="Pin this page" aria-pressed="false" disabled><svg class="i"><use href="#i-pin"/></svg></button>
<button class="nav" id="full" title="Full screen" aria-label="Full screen" aria-pressed="false"><svg class="i"><use href="#i-full"/></svg></button>
<button class="nav" id="gear" title="Settings" aria-label="Settings"><svg class="i"><use href="#i-set"/></svg></button>
<div id="prog"></div>
</div>
<div id="view"><div id="wall" class="wp" hidden><img alt=""><span></span></div><div id="home"><h1>Relay</h1><div class="sb"><svg class="i"><use href="#i-search"/></svg><input id="q" placeholder="Search or enter a web address" autocomplete="off" aria-label="Search"></div><p id="eng"></p><div id="pins" class="pins"></div></div></div>
<dialog id="dlg" aria-labelledby="dt">
<div class="dh"><h2 id="dt">Settings</h2><button class="nav" id="dx" aria-label="Close settings"><svg class="i"><use href="#i-x"/></svg></button></div>
<div class="db">
<nav id="menu" class="branched-menu" aria-label="Settings sections"></nav>
<div>
<section class="sec" data-panel="theme"><h3>Theme</h3><div class="themes" id="themes" role="radiogroup" aria-label="Theme"></div></section>
<section class="sec" data-panel="wall" hidden><h3>Wallpaper</h3>
<div id="wallbox" class="wp" hidden><img alt="Wallpaper preview"><span></span></div>
<label class="lab">Choose an image<input id="wallfile" class="fld" type="file" accept="image/*"></label>
<label class="row"><span>Dim</span><input id="walldim" type="range" min="0" max="85"></label>
<label class="row"><span>Blur</span><input id="wallblur" type="range" min="0" max="30"></label>
<div class="prev"><span></span><button class="btn" id="wallrm" type="button" disabled>Remove wallpaper</button></div>
<p class="note" id="wallnote" role="status">The image stays in this browser and is never uploaded.</p>
</section>
<section class="sec" data-panel="layout" hidden><h3>Layout</h3><div class="row"><span>Density</span><span id="dens"></span></div></section>
<section class="sec" data-panel="disguise" hidden><h3>Browser tab disguise</h3>
<div class="row"><span>Show tab as</span><span id="cloak"></span></div>
<div id="clist"></div>
<details><summary>Add your own</summary>
<label class="lab">Tab title<input id="ctitle" class="fld" maxlength="60" placeholder="For example: Inbox (3)" autocomplete="off"></label>
<label class="lab">Icon (optional)<input id="cicon" class="fld" type="file" accept="image/*"></label>
<div class="prev"><img id="cprev" alt="Icon preview" width="32" height="32"><button class="btn pri" id="csave" type="button">Save and use</button></div>
</details></section>
<section class="sec" data-panel="engine" hidden><h3>Search engine</h3><div class="row"><span>Search with</span><span id="engine"></span></div></section>
<section class="sec" data-panel="full" hidden><h3>Full screen</h3><div class="row"><span>Full screen</span><span id="fullsw"></span></div><p class="note" id="fullnote">Press Esc to leave full screen.</p></section>
<section class="sec" data-panel="fps" hidden><h3>FPS counter</h3>
<div class="row"><span>Show counter</span><span id="fpson"></span></div>
<label class="row"><span>Size</span><input id="fpssize" type="range" min="10" max="64"></label>
<label class="row"><span>Opacity</span><input id="fpsop" type="range" min="20" max="100"></label>
<div class="row"><span>Corner</span><span id="fpspos"></span></div>
<label class="row"><span>Colour</span><input id="fpscolor" type="color"></label>
<div class="row"><span>Dark background</span><span id="fpsbg"></span></div>
<p class="note">Drag the counter to put it anywhere, or pick a corner.</p>
</section>
</div></div></dialog>
<div id="fps" popover="manual" aria-hidden="true"></div>
<script>
(function () {
  var PRE = '/proxy?url=';
  var $ = function (s) { return document.querySelector(s); };
  var store = {
    get: function (k, d) { try { var v = localStorage.getItem(k); return v === null ? d : v; } catch (e) { return d; } },
    set: function (k, v) { try { localStorage.setItem(k, v); } catch (e) {} }
  };
  var root = document.documentElement, strip = $('#strip'), view = $('#view'), home = $('#home'), addr = $('#addr'), q = $('#q'), fav = $('#fav'), dlg = $('#dlg'), prog = $('#prog');
  var tabs = [], cur = null;

  var THEMES = [['auto', 'Auto'], ['daylight', 'Daylight'], ['night', 'Night'], ['paper', 'Paper'], ['sage', 'Sage'], ['dusk', 'Dusk'], ['terminal', 'Terminal'], ['ocean', 'Ocean'], ['sakura', 'Sakura'], ['latte', 'Latte'], ['midnight', 'Midnight'], ['forest', 'Forest'], ['synthwave', 'Synthwave'], ['crimson', 'Crimson']];
  var dark = window.matchMedia('(prefers-color-scheme: dark)');
  var themePref = store.get('relay-theme', 'auto');
  function resolved(p) { return p === 'auto' ? (dark.matches ? 'night' : 'daylight') : p; }
  function applyTheme(p) {
    themePref = p; store.set('relay-theme', p);
    root.setAttribute('data-theme', resolved(p));
    var bs = $('#themes').children;
    for (var i = 0; i < bs.length; i++) {
      bs[i].setAttribute('aria-checked', String(THEMES[i][0] === p));
      bs[i].firstChild.setAttribute('data-theme', resolved(THEMES[i][0]));
    }
  }
  function buildThemes() {
    THEMES.forEach(function (th) {
      var b = document.createElement('button'), s = document.createElement('span'), l = document.createElement('span');
      b.type = 'button'; b.className = 'swb'; b.setAttribute('role', 'radio');
      s.className = 'sw'; l.textContent = th[1];
      b.appendChild(s); b.appendChild(l);
      b.onclick = function () { applyTheme(th[0]); };
      $('#themes').appendChild(b);
    });
  }
  dark.addEventListener('change', function () { if (themePref === 'auto') applyTheme('auto'); });

  var ENGINES = { DuckDuckGo: 'https://duckduckgo.com/?q=', 'DuckDuckGo basic': 'https://duckduckgo.com/html/?q=', Bing: 'https://www.bing.com/search?q=' };
  var reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches, uid = 0;
  function el(tag, cls, parent) { var e = document.createElement(tag); if (cls) e.className = cls; if (tag === 'button') e.type = 'button'; if (parent) parent.appendChild(e); return e; }
  function icon(name, parent) { parent.insertAdjacentHTML('beforeend', '<svg class="i" aria-hidden="true"><use href="#i-' + name + '"/></svg>'); }

  function glideSelect(host, name, options, value, onChange) {
    var id = 'gs' + (++uid), root = el('div', 'glide-select', host), btn = el('button', 'glide-select__trigger', root), label = el('span', '', btn);
    var menu = null, pill, list, active = 0;
    icon('down', btn);
    btn.setAttribute('role', 'combobox'); btn.setAttribute('aria-haspopup', 'listbox'); btn.setAttribute('aria-expanded', 'false'); btn.setAttribute('aria-label', name);
    function selected() { for (var i = 0; i < options.length; i++) if (options[i].value === value) return i; return -1; }
    function show() { var i = selected(); label.textContent = i < 0 ? 'Select…' : options[i].label; }
    function move(i, jump) {
      active = Math.max(0, Math.min(options.length - 1, i));
      pill.style.transitionDuration = jump ? '0ms' : '';
      pill.style.transform = 'translateY(' + active * 35 + 'px)';
      btn.setAttribute('aria-activedescendant', id + '-' + active);
    }
    function close() {
      var m = menu;
      if (!m) return;
      menu = null; m.dataset.state = 'closed';
      setTimeout(function () { m.remove(); }, 130);
      btn.setAttribute('aria-expanded', 'false'); btn.removeAttribute('aria-activedescendant');
    }
    function pick(i) { var v = options[i].value; close(); btn.focus(); if (v !== value) { value = v; show(); onChange(v); } }
    function open() {
      menu = el('div', 'glide-select__menu', root); menu.dataset.state = 'closed';
      list = el('div', 'glide-select__list', menu); list.setAttribute('role', 'listbox'); list.setAttribute('aria-label', name);
      pill = el('span', 'glide-select__pill', list);
      options.forEach(function (o, i) {
        var row = el('div', 'glide-select__option', list);
        row.id = id + '-' + i; row.setAttribute('role', 'option'); row.setAttribute('aria-selected', String(o.value === value));
        el('span', 'glide-select__name', row).textContent = o.label;
        icon('check', row);
        row.onpointerover = function () { move(i); };
        row.onclick = function () { pick(i); };
      });
      var need = menu.offsetHeight + 6, r = root.getBoundingClientRect(), box = dlg.getBoundingClientRect();
      menu.dataset.side = r.bottom + need > box.bottom && r.top - need > box.top ? 'top' : 'bottom';
      void menu.offsetHeight;
      menu.dataset.state = 'open';
      btn.setAttribute('aria-expanded', 'true');
      move(Math.max(0, selected()), true);
    }
    btn.onclick = function () { btn.focus(); if (menu) close(); else open(); };
    btn.onkeydown = function (e) {
      var k = e.key;
      if (!menu) { if (k === 'ArrowDown' || k === 'ArrowUp') { e.preventDefault(); open(); } return; }
      if (k === 'Tab') { close(); return; }
      if (k === 'ArrowDown' || k === 'ArrowUp') move(active + (k === 'ArrowDown' ? 1 : -1), true);
      else if (k === 'Home' || k === 'End') move(k === 'Home' ? 0 : options.length - 1, true);
      else if (k === 'Enter' || k === ' ') pick(active);
      else if (k === 'Escape') close();
      else {
        for (var n = 1; k.length === 1 && n <= options.length; n++) {
          var i = (active + n) % options.length;
          if (options[i].label.toLowerCase().indexOf(k.toLowerCase()) === 0) { move(i, true); break; }
        }
        return;
      }
      e.preventDefault();
    };
    document.addEventListener('pointerdown', function (e) { if (!root.contains(e.target)) close(); }, true);
    show();
    return { set: function (v) { value = v; show(); }, options: function (o) { options = o; close(); show(); } };
  }

  function squishSwitch(host, name, on, onChange) {
    var btn = el('button', 'squish-switch', host), thumb = el('span', 'squish-switch__thumb', el('span', 'squish-switch__track', btn));
    var MIN = 3, MAX = 27, x = 0, v = 0, flow = 0, raf = 0, last = 0, grip = null;
    btn.setAttribute('role', 'switch'); btn.setAttribute('aria-label', name);
    function paint() {
      var s = 1 + Math.min(0.4, Math.abs(flow) / 600) * 0.36;
      thumb.style.transform = 'translateX(' + x + 'px) scale(' + s + ',' + 1 / s + ')';
    }
    function tick(now) {
      var dt = Math.min(0.032, Math.max(0.001, (now - last) / 1000)), goal = on ? MAX : MIN;
      last = now;
      if (grip) v *= 0.85; else { v += (320 * (goal - x) - 29 * v) / 0.9 * dt; x += v * dt; }
      flow += (v - flow) * Math.min(1, dt * 20);
      if (!grip && Math.abs(goal - x) < 0.05 && Math.abs(v) < 0.5 && Math.abs(flow) < 1) { x = goal; v = flow = 0; raf = 0; } else raf = requestAnimationFrame(tick);
      paint();
    }
    function run() {
      if (reduce) { x = on ? MAX : MIN; paint(); }
      else if (!raf) { last = performance.now(); raf = requestAnimationFrame(tick); }
    }
    function set(next) { on = Boolean(next); btn.setAttribute('aria-checked', String(on)); btn.toggleAttribute('data-on', on); run(); }
    function commit(next) { if (next !== on) { set(next); onChange(on); } }
    btn.onpointerdown = function (e) {
      if (e.button !== 0) return;
      grip = { start: e.clientX, grab: e.clientX - x, was: on, moved: false };
      try { btn.setPointerCapture(e.pointerId); } catch (err) {}
      run();
    };
    btn.onpointermove = function (e) {
      if (!grip) return;
      if (Math.abs(e.clientX - grip.start) > 4) grip.moved = true;
      if (!grip.moved) return;
      var nx = Math.max(MIN, Math.min(MAX, e.clientX - grip.grab));
      v = (nx - x) * 60; x = nx;
      commit(nx > (MIN + MAX) / 2);
    };
    btn.onpointerup = function () { var g = grip; grip = null; if (g && !g.moved) commit(!on); run(); };
    btn.onpointercancel = function () { if (grip) commit(grip.was); grip = null; run(); };
    btn.onclick = function (e) { if (e.detail === 0) commit(!on); }; // keyboard
    x = on ? MAX : MIN; set(on); paint();
    return { set: set };
  }

  var SECTIONS = [
    { label: 'Appearance', children: [['theme', 'Theme', 'theme'], ['wall', 'Wallpaper', 'image'], ['layout', 'Layout', 'layout'], ['disguise', 'Tab disguise', 'tabs']] },
    { label: 'Browsing', children: [['engine', 'Search engine', 'search']] },
    { label: 'Tools', children: [['full', 'Full screen', 'full'], ['fps', 'FPS counter', 'gauge']] }
  ];
  function branchedMenu(nav, onSelect) {
    var marker = el('span', 'branched-menu__marker', nav), rows = [], current = '', activeHead = null;
    function place() {
      var open = activeHead && activeHead.parentNode.hasAttribute('data-open');
      if (open) marker.style.top = activeHead.offsetTop + (activeHead.offsetHeight - 16) / 2 + 'px';
      marker.toggleAttribute('data-on', Boolean(open));
    }
    function select(value) {
      current = value;
      rows.forEach(function (r) {
        var on = r.value === value;
        r.btn.toggleAttribute('data-active', on);
        r.btn.setAttribute('aria-current', String(on));
        r.path.style.strokeDashoffset = on ? 0 : r.path.style.strokeDasharray;
        if (on) activeHead = r.head;
      });
      place(); onSelect(current);
    }
    SECTIONS.forEach(function (sec) {
      var box = el('div', 'branched-menu__section', nav), head = el('button', 'branched-menu__head', box);
      var fold = el('div', 'branched-menu__fold', el('div', 'branched-menu__body', box)), tree = el('div', 'branched-menu__tree', fold);
      var NS = 'http://www.w3.org/2000/svg', svg = document.createElementNS(NS, 'svg'), n = sec.children.length;
      function path(cls, d) { var p = document.createElementNS(NS, 'path'); p.setAttribute('class', cls); p.setAttribute('d', d); svg.appendChild(p); return p; }
      function y(k) { return 6 + k * 36 + 18; }
      function branch(k) { return ' V ' + (y(k) - 10) + ' A 10 10 0 0 0 24 ' + y(k) + ' H 32'; }
      head.textContent = sec.label; icon('down', head);
      box.setAttribute('data-open', ''); head.setAttribute('aria-expanded', 'true');
      head.onclick = function () {
        var open = box.toggleAttribute('data-open');
        head.setAttribute('aria-expanded', String(open));
        tree.inert = !open;
        place();
      };
      svg.setAttribute('class', 'branched-menu__lines'); svg.setAttribute('width', 40); svg.setAttribute('height', 12 + n * 36); svg.setAttribute('aria-hidden', 'true');
      tree.appendChild(svg);
      path('branched-menu__base', 'M 14 0 V ' + (y(n - 1) - 10));
      sec.children.forEach(function (c, k) { path('branched-menu__base', 'M 14 ' + (y(k) - 10) + branch(k)); });
      sec.children.forEach(function (c, k) {
        var btn = el('button', 'branched-menu__item', tree), reach = path('branched-menu__reach', 'M 14 0' + branch(k));
        var len = y(k) - 10 + Math.PI * 5 + 8;
        reach.style.strokeDasharray = len; reach.style.strokeDashoffset = len;
        icon(c[2], btn); el('span', '', btn).textContent = c[1];
        btn.onclick = function () { select(c[0]); };
        rows.push({ value: c[0], btn: btn, path: reach, head: head });
      });
    });
    if (window.ResizeObserver) new ResizeObserver(place).observe(nav);
    select('theme');
    return { place: place };
  }

  function engine() { var e = store.get('relay-engine', 'DuckDuckGo'); return ENGINES[e] ? e : 'DuckDuckGo'; }
  function showEngine() { $('#eng').textContent = 'Searching with ' + engine(); }
  var engineSel = glideSelect($('#engine'), 'Search engine', Object.keys(ENGINES).map(opt), '', function (v) { store.set('relay-engine', v); showEngine(); });
  function opt(n) { return { value: n, label: n }; }
  function fillEngines() { engineSel.set(engine()); showEngine(); }

  var ICONS = {
    Inbox: '<rect x="2" y="5" width="20" height="14" rx="2" fill="#d93025"/><path d="M3 7l9 6 9-6" stroke="#fff" stroke-width="2" fill="none"/>',
    Documents: '<rect x="5" y="2" width="14" height="20" rx="2" fill="#1a73e8"/><path d="M8 8h8M8 12h8M8 16h5" stroke="#fff" stroke-width="2"/>',
    Calendar: '<rect x="3" y="4" width="18" height="17" rx="2" fill="#188038"/><path d="M3 9h18M8 13h3M13 13h3M8 17h3" stroke="#fff" stroke-width="2"/>',
    Notes: '<rect x="4" y="3" width="16" height="18" rx="2" fill="#f9ab00"/><path d="M8 9h8M8 13h8" stroke="#fff" stroke-width="2"/>'
  };
  var customs = [], pendingIcon = '';
  function loadCustoms() { try { customs = JSON.parse(store.get('relay-customs', '[]')); } catch (e) { customs = []; } }
  function saveCustoms() { store.set('relay-customs', JSON.stringify(customs)); }
  function svgIcon(body) { return 'data:image/svg+xml,' + encodeURIComponent('<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 24 24">' + body + '</svg>'); }
  function findCustom(name) { for (var i = 0; i < customs.length; i++) if (customs[i].name === name) return customs[i]; return null; }
  function applyCloak(name) {
    var c = findCustom(name);
    if (!c && !ICONS[name]) name = 'Inbox';
    document.title = name;
    fav.href = c && c.icon ? c.icon : svgIcon(ICONS[c ? 'Inbox' : name]);
    cloakSel.set(name);
    store.set('relay-cloak', name);
  }
  var cloakSel = glideSelect($('#cloak'), 'Tab disguise', [], '', applyCloak);
  function fillCloaks() { cloakSel.options(Object.keys(ICONS).concat(customs.map(function (c) { return c.name; })).map(opt)); }
  function readIcon(file, done) {
    var r = new FileReader();
    r.onload = function () {
      var img = new Image();
      img.onload = function () {
        try {
          var w = img.naturalWidth || 64, h = img.naturalHeight || 64, s = Math.min(w, h), c = document.createElement('canvas');
          c.width = c.height = 64;
          c.getContext('2d').drawImage(img, (w - s) / 2, (h - s) / 2, s, s, 0, 0, 64, 64);
          done(c.toDataURL('image/png'));
        } catch (e) { done(''); }
      };
      img.onerror = function () { done(''); };
      img.src = r.result;
    };
    r.onerror = function () { done(''); };
    r.readAsDataURL(file);
  }
  function drawList() {
    var l = $('#clist');
    l.innerHTML = '';
    customs.forEach(function (c) {
      var row = document.createElement('div'), im = document.createElement('img'), sp = document.createElement('span'), b = document.createElement('button');
      row.className = 'crow'; im.width = 20; im.height = 20; im.alt = ''; im.src = c.icon || svgIcon(ICONS.Inbox);
      sp.textContent = c.name; b.type = 'button'; b.className = 'btn'; b.textContent = 'Remove';
      b.onclick = function () {
        customs = customs.filter(function (x) { return x !== c; });
        saveCustoms(); fillCloaks(); drawList();
        applyCloak(document.title === c.name ? 'Inbox' : document.title);
      };
      row.appendChild(im); row.appendChild(sp); row.appendChild(b); l.appendChild(row);
    });
  }
  $('#cicon').onchange = function () {
    var f = this.files && this.files[0];
    if (!f) return;
    readIcon(f, function (url) { if (url) { pendingIcon = url; $('#cprev').src = url; } else alert('That file could not be used as an icon.'); });
  };
  $('#csave').onclick = function () {
    var name = $('#ctitle').value.trim(), c;
    if (!name) { $('#ctitle').focus(); return; }
    c = findCustom(name);
    if (c) { if (pendingIcon) c.icon = pendingIcon; } else customs.push({ name: name, icon: pendingIcon });
    saveCustoms(); fillCloaks(); drawList(); applyCloak(name);
    pendingIcon = ''; $('#ctitle').value = ''; $('#cicon').value = ''; $('#cprev').removeAttribute('src');
  };

  function target(s) {
    s = s.trim();
    if (/^https?:\/\//i.test(s)) return s;
    if (/^[^\s\/]+\.[^\s\/]+(\/\S*)?$/.test(s)) return 'https://' + s;
    return ENGINES[engine()] + encodeURIComponent(s);
  }
  function realUrl(href) {
    try {
      var u = new URL(href);
      if (u.pathname !== '/proxy') return '';
      var f = u.searchParams.get('__pxform');
      if (f) { u.searchParams.delete('__pxform'); var d = new URL(f); d.search = u.searchParams.toString(); return d.href; }
      return u.searchParams.get('url') || '';
    } catch (e) { return ''; }
  }
  function host(u) { try { return new URL(u).hostname.replace(/^www\./, ''); } catch (e) { return u; } }

  function newTab() {
    var t = { url: '', title: 'New tab', host: '', started: false, loading: false, frame: document.createElement('iframe'), el: null };
    t.frame.setAttribute('sandbox', 'allow-scripts allow-same-origin allow-forms allow-modals allow-downloads');
    t.frame.title = 'Page';
    t.frame.allowFullscreen = true; // lets videos inside pages fill the screen
    t.frame.style.display = 'none';
    t.frame.addEventListener('load', function () { t.loading = false; draw(); });
    view.appendChild(t.frame);
    tabs.push(t);
    select(t);
    return t;
  }
  function load(t, src) { t.started = true; t.loading = true; t.title = 'Loading…'; t.frame.src = src; draw(); }
  function visit(t, text) {
    var url = target(text);
    // DuckDuckGo's app reads the search words from the page's own address, so repeat them there.
    var words = url.indexOf(ENGINES.DuckDuckGo) === 0 ? '&' + url.slice(url.indexOf('?') + 1) : '';
    load(t, PRE + encodeURIComponent(url) + words);
  }
  function select(t) { cur = t; draw(); if (!t.started) q.focus(); }
  function closeTab(t) {
    var i = tabs.indexOf(t), el = t.el;
    tabs.splice(i, 1);
    t.frame.remove();
    if (el) { el.classList.add('out'); el.style.pointerEvents = 'none'; setTimeout(function () { el.remove(); }, 120); }
    if (!tabs.length) { newTab(); return; }
    if (cur === t) cur = tabs[Math.max(0, i - 1)];
    draw();
  }
  function faviconInto(fi, real) {
    var img = fi.querySelector('img');
    fi.querySelector('b').textContent = (host(real).charAt(0) || '•').toUpperCase();
    fi.classList.remove('ok');
    img.onload = function () { fi.classList.add('ok'); };
    img.onerror = function () { fi.classList.remove('ok'); };
    try { img.src = PRE + encodeURIComponent(new URL(real).origin + '/favicon.ico'); } catch (e) {}
  }
  function setIcon(t, real) { var fi = t.el && t.el.querySelector('.fi'); if (fi) faviconInto(fi, real); }

  var pins = [];
  function loadPins() { try { pins = JSON.parse(store.get('relay-pins', '[]')); } catch (e) { pins = []; } }
  function isPinned(u) { return pins.some(function (p) { return p.url === u; }); }
  function savePins() { store.set('relay-pins', JSON.stringify(pins)); drawPins(); draw(); }
  function drawPins() {
    var box = $('#pins');
    box.innerHTML = '';
    pins.forEach(function (p) {
      var w = document.createElement('div'), b = document.createElement('button'), x = document.createElement('button'), n = document.createElement('span');
      w.className = 'pin';
      b.type = 'button'; b.className = 'pb';
      b.innerHTML = '<span class="fi"><b>•</b><img alt=""></span>';
      n.textContent = p.title || host(p.url); b.appendChild(n);
      x.type = 'button'; x.className = 'x'; x.setAttribute('aria-label', 'Remove ' + (p.title || host(p.url)));
      x.innerHTML = '<svg class="i"><use href="#i-x"/></svg>';
      b.onclick = function () { visit(cur, p.url); };
      x.onclick = function () { pins = pins.filter(function (z) { return z !== p; }); savePins(); };
      w.appendChild(b); w.appendChild(x); box.appendChild(w);
      faviconInto(b.firstChild, p.url);
    });
  }

  function draw() {
    tabs.forEach(function (t) {
      if (!t.el) {
        t.el = document.createElement('div');
        t.el.className = 'tab';
        t.el.setAttribute('role', 'tab');
        t.el.tabIndex = 0;
        t.el.innerHTML = '<span class="fi"><b>•</b><img alt=""></span><span class="t"></span><button class="x" aria-label="Close tab"><svg class="i"><use href="#i-x"/></svg></button>';
        t.el.onclick = function () { select(t); };
        t.el.onkeydown = function (e) { if ((e.key === 'Enter' || e.key === ' ') && e.target === t.el) { e.preventDefault(); select(t); } };
        t.el.querySelector('.x').onclick = function (e) { e.stopPropagation(); closeTab(t); };
        strip.insertBefore(t.el, $('#plus'));
      }
      t.el.querySelector('.t').textContent = t.title;
      t.el.classList.toggle('on', t === cur);
      t.el.setAttribute('aria-selected', String(t === cur));
      t.frame.style.display = t === cur && t.started ? 'block' : 'none';
    });
    home.style.display = cur && !cur.started ? 'flex' : 'none';
    prog.className = cur && cur.loading ? 'on' : '';
    var pb = $('#pin');
    pb.disabled = !(cur && cur.url);
    pb.classList.toggle('on', Boolean(cur && cur.url && isPinned(cur.url)));
    pb.setAttribute('aria-pressed', String(pb.classList.contains('on')));
    if (document.activeElement !== addr) addr.value = cur ? cur.url : '';
  }

  setInterval(function () {
    var changed = false;
    tabs.forEach(function (t) {
      if (!t.started) return;
      try {
        var real = realUrl(t.frame.contentWindow.location.href);
        if (!real) return;
        var title = t.frame.contentDocument.title || host(real);
        if (real !== t.url) { t.url = real; changed = true; }
        if (host(real) !== t.host) { t.host = host(real); setIcon(t, real); }
        if (title !== t.title) { t.title = title; changed = true; }
      } catch (e) {}
    });
    if (changed) draw();
  }, 700);

  $('#plus').onclick = newTab;
  $('#back').onclick = function () { try { cur.frame.contentWindow.history.back(); } catch (e) {} };
  $('#fwd').onclick = function () { try { cur.frame.contentWindow.history.forward(); } catch (e) {} };
  $('#rel').onclick = function () { try { cur.frame.contentWindow.location.reload(); } catch (e) {} };
  $('#pin').onclick = function () {
    if (!cur || !cur.url) return;
    if (isPinned(cur.url)) pins = pins.filter(function (p) { return p.url !== cur.url; });
    else if (pins.length < 12) pins.push({ url: cur.url, title: cur.title });
    savePins();
  };
  function applyDensity(v) { root.setAttribute('data-density', v); store.set('relay-density', v); densSel.set(v); }
  var densSel = glideSelect($('#dens'), 'Density', [{ value: 'comfortable', label: 'Comfortable' }, { value: 'compact', label: 'Compact' }], '', applyDensity);
  var wallSrc = store.get('relay-wall', ''), wallFx = { dim: 35, blur: 0 };
  try { Object.assign(wallFx, JSON.parse(store.get('relay-wallfx', '{}'))); } catch (e) {}
  function wallApply() {
    var box = $('#wallbox');
    [$('#wall'), box].forEach(function (layer) {
      layer.hidden = !wallSrc;
      if (!wallSrc) return;
      var img = layer.querySelector('img');
      // The small preview gets proportionally less blur, so it looks like the real thing.
      var blur = layer === box ? wallFx.blur * box.offsetWidth / (view.offsetWidth || 1) : wallFx.blur;
      if (img.getAttribute('src') !== wallSrc) img.src = wallSrc;
      img.style.filter = blur ? 'blur(' + blur + 'px)' : '';
      img.style.transform = 'scale(' + (1 + blur / 150) + ')'; // hides the soft edge that blur leaves
      layer.querySelector('span').style.opacity = wallFx.dim / 100;
    });
    view.classList.toggle('walled', Boolean(wallSrc));
    $('#wallrm').disabled = !wallSrc;
  }
  function wallNote(text) { $('#wallnote').textContent = text; }
  function wallSave(value) { try { localStorage.setItem('relay-wall', value); return true; } catch (e) { return false; } }
  // Shrinks the photo so it fits in browser storage, smaller again if the first try does not fit.
  function wallUse(file) {
    var url = URL.createObjectURL(file), img = new Image();
    function shrink(edge, quality) {
      var k = Math.min(1, edge / Math.max(img.naturalWidth, img.naturalHeight)), c = document.createElement('canvas');
      c.width = Math.round(img.naturalWidth * k) || 1; c.height = Math.round(img.naturalHeight * k) || 1;
      c.getContext('2d').drawImage(img, 0, 0, c.width, c.height);
      return c.toDataURL('image/jpeg', quality);
    }
    img.onload = function () {
      wallSrc = shrink(1920, 0.85);
      var saved = wallSave(wallSrc);
      if (!saved) { wallSrc = shrink(1280, 0.7); saved = wallSave(wallSrc); }
      wallNote(saved ? 'Wallpaper saved in this browser.' : 'Browser storage is full or blocked, so this wallpaper lasts until you reload.');
      URL.revokeObjectURL(url);
      wallApply(); wallApply(); // the second pass sizes the preview's blur now that it is visible
    };
    img.onerror = function () { URL.revokeObjectURL(url); wallNote('That file could not be opened as an image.'); };
    img.src = url;
  }
  $('#wallfile').onchange = function () { if (this.files && this.files[0]) wallUse(this.files[0]); this.value = ''; };
  $('#wallrm').onclick = function () {
    wallSrc = ''; wallSave(''); wallNote('Wallpaper removed.'); wallApply();
  };
  [['#walldim', 'dim'], ['#wallblur', 'blur']].forEach(function (pair) {
    var input = $(pair[0]);
    input.value = wallFx[pair[1]];
    input.oninput = function () { wallFx[pair[1]] = Number(input.value); store.set('relay-wallfx', JSON.stringify(wallFx)); wallApply(); };
  });
  wallApply();

  var fpsBox = $('#fps'), fps = { on: false, size: 18, opacity: 100, pos: 'br', x: 1, y: 1, color: '#39d65f', bg: true };
  var fpsFrame = 0, fpsCount = 0, fpsSince = 0, fpsLast = 0;
  try { Object.assign(fps, JSON.parse(store.get('relay-fps', '{}'))); } catch (e) {}
  function fpsTick(now) {
    if (now - fpsLast > 1000) { fpsSince = now; fpsCount = 0; } else fpsCount++; // start over after the tab was hidden
    fpsLast = now;
    if (now - fpsSince >= 500) { fpsBox.textContent = Math.round(fpsCount * 1000 / (now - fpsSince)) + ' FPS'; fpsSince = now; fpsCount = 0; }
    fpsFrame = requestAnimationFrame(fpsTick);
  }
  // Re-opening puts the counter above the settings window and the full-screen layer.
  function fpsRaise() {
    if (!fpsBox.showPopover) return;
    if (fpsBox.matches(':popover-open')) fpsBox.hidePopover();
    if (fps.on) fpsBox.showPopover();
  }
  function fpsApply() {
    store.set('relay-fps', JSON.stringify(fps));
    fpsBox.style.fontSize = fps.size + 'px'; fpsBox.style.opacity = fps.opacity / 100; fpsBox.style.color = fps.color;
    fpsPlace(); fpsBox.classList.toggle('bg', fps.bg);
    fpsRaise();
    cancelAnimationFrame(fpsFrame);
    if (fps.on) { fpsBox.textContent = '-- FPS'; fpsLast = 0; fpsFrame = requestAnimationFrame(fpsTick); }
  }
  function fpsSet(key, value) { fps[key] = value; fpsApply(); }
  // x and y run from 0 to 1. Shifting back by the same share of its own size keeps the counter on screen at any size.
  function fpsPlace() {
    var free = fps.pos === 'free';
    fpsBox.setAttribute('data-pos', fps.pos);
    fpsBox.style.left = free ? fps.x * 100 + '%' : '';
    fpsBox.style.top = free ? fps.y * 100 + '%' : '';
    fpsBox.style.transform = free ? 'translate(' + -fps.x * 100 + '%,' + -fps.y * 100 + '%)' : '';
  }
  var fpsGrab = null;
  function share(at, room) { return room > 0 ? Math.max(0, Math.min(1, at / room)) : 0; }
  fpsBox.onpointerdown = function (e) {
    if (e.button !== 0) return;
    var r = fpsBox.getBoundingClientRect();
    fpsGrab = { x: e.clientX - r.left, y: e.clientY - r.top };
    try { fpsBox.setPointerCapture(e.pointerId); } catch (err) {}
    e.preventDefault();
  };
  fpsBox.onpointermove = function (e) {
    if (!fpsGrab) return;
    fps.pos = 'free';
    fps.x = share(e.clientX - fpsGrab.x, root.clientWidth - fpsBox.offsetWidth);
    fps.y = share(e.clientY - fpsGrab.y, root.clientHeight - fpsBox.offsetHeight);
    fpsPlace();
  };
  fpsBox.onpointerup = fpsBox.onpointercancel = function () {
    if (!fpsGrab) return;
    fpsGrab = null;
    fpsCorner.set(fps.pos);
    store.set('relay-fps', JSON.stringify(fps));
  };
  squishSwitch($('#fpson'), 'Show FPS counter', fps.on, function (v) { fpsSet('on', v); });
  squishSwitch($('#fpsbg'), 'Dark background', fps.bg, function (v) { fpsSet('bg', v); });
  var fpsCorner = glideSelect($('#fpspos'), 'Corner', [{ value: 'tl', label: 'Top left' }, { value: 'tr', label: 'Top right' }, { value: 'bl', label: 'Bottom left' }, { value: 'br', label: 'Bottom right' }, { value: 'free', label: 'Where I dragged it' }], fps.pos, function (v) { fpsSet('pos', v); });
  [['#fpssize', 'size'], ['#fpsop', 'opacity'], ['#fpscolor', 'color']].forEach(function (pair) {
    var input = $(pair[0]);
    input.value = fps[pair[1]];
    input.oninput = function () { fpsSet(pair[1], input.type === 'range' ? Number(input.value) : input.value); };
  });

  var fullBtn = $('#full'), fullSw = squishSwitch($('#fullsw'), 'Full screen', false, toggleFull);
  function syncFull() {
    var on = Boolean(document.fullscreenElement);
    fullSw.set(on); fullBtn.classList.toggle('on', on); fullBtn.setAttribute('aria-pressed', String(on));
    fpsRaise();
  }
  function fullRefused() { syncFull(); $('#fullnote').textContent = 'This browser did not allow full screen here.'; }
  function toggleFull() {
    if (!root.requestFullscreen) { fullRefused(); return; }
    var p = document.fullscreenElement ? document.exitFullscreen() : root.requestFullscreen();
    if (p) p.catch(fullRefused);
  }
  fullBtn.onclick = toggleFull;
  if (!root.requestFullscreen) fullBtn.style.display = 'none';
  document.addEventListener('fullscreenchange', syncFull);

  var menu = branchedMenu($('#menu'), function (value) {
    var panels = dlg.querySelectorAll('[data-panel]');
    for (var i = 0; i < panels.length; i++) panels[i].hidden = panels[i].getAttribute('data-panel') !== value;
    if (value === 'wall') wallApply();
    // On a phone the panel sits under the menu, so bring it into view.
    if (dlg.open && window.matchMedia('(max-width: 640px)').matches) dlg.querySelector('[data-panel="' + value + '"]').scrollIntoView({ block: 'nearest' });
  });
  $('#gear').onclick = function () { dlg.showModal(); menu.place(); dlg.appendChild(fpsBox); fpsRaise(); };
  dlg.addEventListener('close', function () { document.body.appendChild(fpsBox); fpsRaise(); });
  fpsApply();
  $('#dx').onclick = function () { dlg.close(); };
  dlg.addEventListener('click', function (e) { if (e.target === dlg) dlg.close(); });
  addr.onfocus = function () { addr.select(); };
  addr.onkeydown = function (e) { if (e.key === 'Enter' && addr.value.trim()) { visit(cur, addr.value); addr.blur(); } };
  q.onkeydown = function (e) { if (e.key === 'Enter' && q.value.trim()) { visit(cur, q.value); q.value = ''; } };

  window.__relayOpen = function (href) { load(newTab(), href); };

  loadCustoms(); fillCloaks(); drawList(); buildThemes(); fillEngines(); loadPins(); drawPins();
  applyDensity(store.get('relay-density', 'comfortable') === 'compact' ? 'compact' : 'comfortable');
  applyTheme(themePref);
  applyCloak(store.get('relay-cloak', 'Inbox'));
  newTab();
})();
</script>
</body></html>
`;

// ---------- URL rewriting ----------
function toProxy(raw, base) {
  if (raw == null) return raw;
  const s = String(raw).trim();
  if (!s || SKIP.test(s)) return raw;
  let u;
  try { u = new URL(s, base); } catch { return raw; }
  if (!/^https?:$/.test(u.protocol)) return raw;
  const hash = u.hash;
  u.hash = '';
  return PREFIX + encodeURIComponent(u.href) + hash;
}

// A URL runs to the next space and may contain commas; only a trailing comma separates candidates.
function rewriteSrcset(v, base) {
  return Array.from(v.matchAll(/[\s,]*(\S*[^\s,])(\s+[^,]+)?/g),
    ([, u, d = '']) => toProxy(u, base) + d.trimEnd()).join(', ');
}

const rewriteRefresh = (v, base) => v.replace(
  /(url=)\s*(.+)$/i, (m, p, u) => p + toProxy(u.replace(/^['"]|['"]$/g, ''), base));

function rewriteCss(css, base) {
  return css
    .replace(/url\(\s*(['"]?)(.*?)\1\s*\)/gi, (m, q, u) => `url(${q}${toProxy(u, base)}${q})`)
    .replace(/@import\s+(['"])(.*?)\1/gi, (m, q, u) => `@import ${q}${toProxy(u, base)}${q}`);
}

// Points the imports inside JavaScript files back through the proxy.
function rewriteJs(code, base) {
  let imports;
  try { [imports] = parse(code); } catch { return code; }
  let out = '', last = 0;
  for (const { n, s, e, d } of imports) {
    if (!n || !/^(\.{0,2}\/|https?:\/\/)/i.test(n)) continue;
    const to = toProxy(n, base).replace(/'/g, '%27');
    out += code.slice(last, s) + (d > -1 ? JSON.stringify(to) : to);
    last = e;
  }
  return out + code.slice(last);
}

// Runs inside the proxied page: catches URLs that scripts build at runtime.
function clientPatch(PREFIX, BASE) {
  const skip = /^(#|data:|javascript:|mailto:|tel:|blob:|about:)/i;
  const px = (raw) => {
    try {
      const s = String(raw).trim();
      if (!s || skip.test(s) || s.startsWith(PREFIX) || s.startsWith(location.origin + PREFIX)) return raw;
      let u = new URL(s, BASE);
      // Scripts often build addresses from location.origin, which is the proxy's.
      if (u.origin === location.origin) u = new URL(u.pathname + u.search + u.hash, BASE);
      if (!/^https?:$/.test(u.protocol)) return raw;
      const hash = u.hash;
      u.hash = '';
      return PREFIX + encodeURIComponent(u.href) + hash;
    } catch { return raw; }
  };

  const _fetch = window.fetch;
  window.fetch = function (input, init) {
    if (typeof input === 'string' || input instanceof URL) input = px(input);
    return _fetch.call(this, input, init);
  };

  const _open = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function (m, u, ...rest) { return _open.call(this, m, px(u), ...rest); };

  const _beacon = navigator.sendBeacon;
  if (_beacon) navigator.sendBeacon = (u, data) => _beacon.call(navigator, px(u), data);
  if (window.EventSource) window.EventSource = class extends EventSource { constructor(u, o) { super(px(u), o); } };

  // location.href = 'https://elsewhere' can't be patched, so catch the navigation (where supported).
  window.navigation?.addEventListener('navigate', (e) => {
    const to = new URL(e.destination.url);
    if (to.origin === location.origin || !/^https?:$/.test(to.protocol)) return;
    if (!e.cancelable || e.formData || e.downloadRequest !== null) return;
    e.preventDefault();
    location.assign(px(to.href));
  });

  const attrs = new Set(['src', 'href', 'action', 'formaction', 'poster', 'data-src']);
  const _set = Element.prototype.setAttribute;
  Element.prototype.setAttribute = function (n, v) {
    return _set.call(this, n, attrs.has(String(n).toLowerCase()) ? px(v) : v);
  };

  // Pictures and videos that scripts add as raw HTML still have the site's own short paths.
  new MutationObserver((changes) => {
    for (const c of changes) for (const n of c.addedNodes) {
      if (n.nodeType !== 1) continue;
      for (const el of [n, ...n.querySelectorAll('[src],[poster]')]) {
        for (const a of ['src', 'poster']) {
          const v = el.getAttribute(a);
          if (v != null && px(v) !== v) _set.call(el, a, px(v));
        }
      }
    }
  }).observe(document, { childList: true, subtree: true });

  const props = [
    [HTMLAnchorElement, 'href'], [HTMLLinkElement, 'href'], [HTMLImageElement, 'src'],
    [HTMLScriptElement, 'src'], [HTMLIFrameElement, 'src'], [HTMLSourceElement, 'src'],
    [HTMLMediaElement, 'src'], [HTMLFormElement, 'action'],
  ];
  for (const [C, p] of props) {
    const d = Object.getOwnPropertyDescriptor(C.prototype, p);
    if (d && d.set) Object.defineProperty(C.prototype, p, { ...d, set(v) { d.set.call(this, px(v)); } });
  }

  let T = null;
  try { if (window.top !== window && window.top.__relayOpen) T = window.top; } catch { /* not inside the tab shell */ }
  const _win = window.open;
  window.open = function (u, ...rest) {
    if (T && u) { T.__relayOpen(new URL(px(u), location.href).href); return null; }
    return _win.call(window, u ? px(u) : u, ...rest);
  };
  document.addEventListener('click', (e) => {
    const a = T && e.target.closest ? e.target.closest('a[target="_blank"]') : null;
    if (a && a.href) { e.preventDefault(); T.__relayOpen(a.href); }
  }, true);
  for (const k of ['pushState', 'replaceState']) {
    const f = history[k];
    history[k] = function (s, t, u) { return f.call(this, s, t, u == null ? u : px(u)); };
  }
}
const CLIENT_TEMPLATE = `(${clientPatch.toString()})(${JSON.stringify(PREFIX)}, __BASE__)`;

const URL_ATTRS = ['href', 'src', 'action', 'formaction', 'poster', 'data-src'];
const URL_SELECTOR = '[href],[src],[action],[formaction],[poster],[data-src],[srcset]';

function rewriteHtml(html, pageUrl) {
  const $ = cheerio.load(html);
  const baseHref = $('base[href]').first().attr('href');
  const base = baseHref ? new URL(baseHref, pageUrl).href : pageUrl;
  $('base').remove();
  $('meta[name="referrer" i]').remove(); // the referer fallback in the server needs it

  $('meta[http-equiv]').each((_, el) => {
    const kind = ($(el).attr('http-equiv') || '').toLowerCase();
    if (kind === 'content-security-policy') $(el).remove();
    if (kind === 'refresh') {
      $(el).attr('content', rewriteRefresh($(el).attr('content') || '', base));
    }
  });

  $(URL_SELECTOR).each((_, el) => {
    const $el = $(el);
    for (const a of URL_ATTRS) {
      const v = $el.attr(a);
      if (v != null) $el.attr(a, toProxy(v, base));
    }
    const ss = $el.attr('srcset');
    if (ss) $el.attr('srcset', rewriteSrcset(ss, base));
    $el.removeAttr('integrity').removeAttr('nonce');
  });

  // A GET form replaces the action's query string on submit, which would drop ?url=.
  // Carry the real destination in a hidden field instead and rebuild it in proxy().
  $('form').each((_, el) => {
    const $f = $(el);
    if (($f.attr('method') || 'get').toLowerCase() !== 'get') return;
    const a = $f.attr('action') || '';
    const dest = a === '' ? pageUrl
      : a.startsWith(PREFIX) ? decodeURIComponent(a.slice(PREFIX.length).split('#')[0]) : null;
    if (!dest) return;
    const safe = dest.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
    $f.attr('action', PATH).prepend(`<input type="hidden" name="__pxform" value="${safe}">`);
  });

  $('style').each((_, el) => { $(el).text(rewriteCss($(el).text(), base)); });
  $('[style]').each((_, el) => { $(el).attr('style', rewriteCss($(el).attr('style'), base)); });

  $('script[type="module"]:not([src])').each((_, el) => { $(el).text(rewriteJs($(el).text(), base)); });

  const baseJson = JSON.stringify(base).replace(/</g, '\\u003c');
  const script = CLIENT_TEMPLATE.replace('__BASE__', () => baseJson);
  $('head').prepend(`<script>${script}</script>`);
  return $.html();
}

// ---------- safety: don't let the proxy reach private networks ----------
const blockList = (type, ranges) => {
  const list = new net.BlockList();
  for (const [ip, bits] of ranges) list.addSubnet(ip, bits, type);
  return list;
};
const PRIVATE_V4 = blockList('ipv4', [['0.0.0.0', 8], ['10.0.0.0', 8], ['100.64.0.0', 10], ['127.0.0.0', 8],
  ['169.254.0.0', 16], ['172.16.0.0', 12], ['192.0.0.0', 24], ['192.168.0.0', 16], ['198.18.0.0', 15], ['224.0.0.0', 3]]);
// IPv6 is the other way round: allow only global unicast, minus ranges that can wrap an IPv4 address.
const GLOBAL_V6 = blockList('ipv6', [['2000::', 3]]);
const SPECIAL_V6 = blockList('ipv6', [['2001::', 32], ['2001:db8::', 32], ['2002::', 16]]);

function isPrivateIp(ip) {
  if (net.isIPv4(ip)) return PRIVATE_V4.check(ip, 'ipv4');
  return !GLOBAL_V6.check(ip, 'ipv6') || SPECIAL_V6.check(ip, 'ipv6');
}

const BLOCKED = 'Blocked: private or local address';

// Checks the address the socket will really use, so a DNS answer can't change between check and connect.
function safeLookup(hostname, options, callback) {
  dns.lookup(hostname, { ...options, all: true }, (err, addrs) => {
    if (!err && !ALLOW_PRIVATE && addrs.some((a) => isPrivateIp(a.address))) err = new Error(BLOCKED);
    if (err) return callback(err);
    if (options.all) return callback(null, addrs);
    callback(null, addrs[0].address, addrs[0].family);
  });
}
const agent = new Agent({ connect: { lookup: safeLookup } });

// IP literals never reach safeLookup.
function assertPublic(hostname) {
  const host = hostname.replace(/^\[|\]$/g, '');
  if (!ALLOW_PRIVATE && net.isIP(host) && isPrivateIp(host)) throw new Error(BLOCKED);
}

// ---------- helpers ----------
function getJar(req, res) {
  const m = /(?:^|;\s*)__pxsid=([a-f0-9]+)/.exec(req.headers.cookie || '');
  let id = m && m[1];
  let jar = jars.get(id);
  if (jar) jars.delete(id); // re-inserted below, so the oldest unused jar is always first
  else {
    id = crypto.randomBytes(16).toString('hex');
    jar = new CookieJar();
    if (jars.size >= MAX_JARS) jars.delete(jars.keys().next().value);
    const secure = req.headers['x-forwarded-proto'] === 'https' ? '; Secure' : '';
    res.setHeader('Set-Cookie', `__pxsid=${id}; Path=/; HttpOnly; SameSite=Lax${secure}`);
  }
  jars.set(id, jar);
  return jar;
}

// The real address a /proxy request stands for, including GET forms (see rewriteHtml).
function destination(u) {
  const form = u.searchParams.get('__pxform');
  if (form === null) return u.searchParams.get('url');
  try {
    const dest = new URL(form);
    const query = new URLSearchParams(u.searchParams);
    query.delete('__pxform');
    dest.search = query.toString();
    return dest.href;
  } catch { return null; }
}

function realFromProxyUrl(ref) {
  try {
    const u = new URL(ref);
    return u.pathname === PATH ? destination(u) : null;
  } catch { return null; }
}

function decode(buf, type) {
  // Header first, then the file's own declaration (many Shift_JIS and EUC-JP pages only have that).
  const head = buf.subarray(0, 4096).toString('latin1');
  const label = /charset=["']?([\w-]+)/i.exec(type)?.[1]
    || /<meta[^>]+charset\s*=\s*["']?\s*([\w-]+)/i.exec(head)?.[1]
    || /^@charset "([\w-]+)"/.exec(head)?.[1]
    || 'utf-8';
  try { return new TextDecoder(label).decode(buf); } catch { return new TextDecoder().decode(buf); }
}

function page(res, status, text) {
  if (res.headersSent) return res.end();
  res.writeHead(status, { 'content-type': 'text/html; charset=utf-8' });
  res.end(`<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<body style="font:17px system-ui;max-width:560px;margin:15vh auto;padding:0 20px">
<h2>Could not open that page</h2><p>${text.replace(/[<>&]/g, '')}</p><p><a href="javascript:history.back()">Go back</a></p></body>`);
}

const DROP = new Set([
  'content-security-policy', 'content-security-policy-report-only', 'x-frame-options', 'set-cookie',
  'content-encoding', 'transfer-encoding', 'connection', 'strict-transport-security',
  'cross-origin-opener-policy', 'cross-origin-embedder-policy', 'cross-origin-resource-policy',
  'permissions-policy', 'report-to', 'nel', 'clear-site-data',
  'service-worker-allowed', 'link', 'alt-svc', 'keep-alive',
]);
const FORWARD = ['user-agent', 'accept', 'accept-language', 'content-type', 'range', 'cache-control',
  'if-none-match', 'if-modified-since', 'x-requested-with', 'x-csrf-token', 'x-xsrf-token'];
const COMPRESSIBLE = /^text\/(?!event-stream)|javascript|json|xml|wasm/;
const gzip = promisify(zlib.gzip);

async function readCapped(stream, max) {
  const chunks = [];
  let size = 0;
  for await (const c of stream) {
    if ((size += c.length) > max) throw new Error('That page is too large to open.');
    chunks.push(c);
  }
  return Buffer.concat(chunks);
}

// ---------- routes ----------
function go(url, res) {
  const q = (url.searchParams.get('q') || '').trim();
  if (!q) { res.writeHead(302, { Location: '/' }); return res.end(); }
  let target;
  if (/^https?:\/\//i.test(q)) target = q;
  else if (/^[^\s/]+\.[^\s/]+(\/\S*)?$/.test(q)) target = `https://${q}`;
  else target = `https://duckduckgo.com/?q=${encodeURIComponent(q)}`;
  const words = target.startsWith('https://duckduckgo.com/?q=') ? `&${target.slice(target.indexOf('?') + 1)}` : '';
  res.writeHead(302, { Location: PREFIX + encodeURIComponent(target) + words });
  res.end();
}

async function proxy(req, res, url) {
  let target;
  try { target = new URL(destination(url)); } catch { return page(res, 400, 'That is not a valid web address.'); }
  if (!/^https?:$/.test(target.protocol)) return page(res, 400, 'Only http and https addresses work.');
  assertPublic(target.hostname);

  const jar = getJar(req, res);
  const headers = {};
  for (const h of FORWARD) {
    if (req.headers[h]) headers[h] = req.headers[h];
  }
  // Site API tokens only: never pass on a Basic login meant for a server in front of this one.
  if (/^bearer /i.test(req.headers.authorization || '')) headers.authorization = req.headers.authorization;
  const realRef = realFromProxyUrl(req.headers.referer);
  if (realRef) {
    headers.referer = realRef;
    if (req.headers.origin) headers.origin = new URL(realRef).origin;
  } else if (req.headers.origin) {
    headers.origin = target.origin;
  }
  const cookie = await jar.getCookieString(target.href);
  if (cookie) headers.cookie = cookie;

  let body;
  if (req.method !== 'GET' && req.method !== 'HEAD') {
    const chunks = [];
    let size = 0;
    // Keep draining past the limit, so the browser receives the error and not a reset connection.
    for await (const c of req) if ((size += c.length) <= MAX_BODY) chunks.push(c);
    if (size > MAX_BODY) return page(res, 413, 'That upload is too large.');
    body = Buffer.concat(chunks);
  }

  const ac = new AbortController();
  res.on('close', () => ac.abort());
  const timer = setTimeout(() => ac.abort(new Error('The site took too long to answer.')), 30000);
  const up = await upstreamFetch(target, { method: req.method, headers, body, redirect: 'manual', signal: ac.signal, dispatcher: agent })
    .finally(() => clearTimeout(timer));

  for (const c of up.headers.getSetCookie()) await jar.setCookie(c, target.href, { ignoreError: true });

  const out = {};
  up.headers.forEach((v, k) => { if (!DROP.has(k)) out[k] = v; });
  if (out.location) out.location = toProxy(out.location, target.href);
  if (out.refresh) out.refresh = rewriteRefresh(out.refresh, target.href);
  out['referrer-policy'] = 'same-origin';
  if (up.headers.get('content-encoding')) delete out['content-length'];

  const type = (up.headers.get('content-type') || '').toLowerCase();
  const dest = req.headers['sec-fetch-dest'];
  const isDocument = !dest || dest === 'document' || dest === 'iframe' || dest === 'frame';
  const isHtml = type.includes('text/html') && isDocument;
  const isCss = type.includes('text/css');
  const isJs = /(java|ecma)script/.test(type) && up.status === 200 && (!dest || dest === 'script' || dest === 'worker');

  const canZip = /\bgzip\b/.test(req.headers['accept-encoding'] || '');

  if (req.method !== 'HEAD' && up.body && (isHtml || isCss || isJs)) {
    const text = decode(await readCapped(up.body, MAX_REWRITE), type);
    let result = isHtml ? rewriteHtml(text, target.href) : isCss ? rewriteCss(text, target.href) : rewriteJs(text, target.href);
    // The upstream validators describe the original file, not the rewritten one.
    delete out.etag;
    delete out['last-modified'];
    delete out['content-length'];
    out['content-type'] = `${isHtml ? 'text/html' : isCss ? 'text/css' : 'text/javascript'}; charset=utf-8`;
    if (canZip && up.status !== 206) {
      result = await gzip(result);
      out['content-encoding'] = 'gzip';
      out.vary = out.vary ? `${out.vary}, Accept-Encoding` : 'Accept-Encoding';
    }
    res.writeHead(up.status, out);
    return res.end(result);
  }

  const zip = canZip && up.status === 200 && up.body && req.method !== 'HEAD' && COMPRESSIBLE.test(type);
  if (zip) {
    delete out['content-length'];
    delete out['accept-ranges'];
    out['content-encoding'] = 'gzip';
    out.vary = out.vary ? `${out.vary}, Accept-Encoding` : 'Accept-Encoding';
  }
  res.writeHead(up.status, out);
  if (!up.body || req.method === 'HEAD') return res.end();
  // Sync flush keeps streamed responses arriving chunk by chunk.
  const steps = zip ? [zlib.createGzip({ flush: zlib.constants.Z_SYNC_FLUSH })] : [];
  await pipeline(Readable.fromWeb(up.body), ...steps, res).catch(() => {});
}

http.createServer(async (req, res) => {
  try {
    const url = new URL(req.url, 'http://localhost');
    // A service worker from any visited site would control this whole origin, sign-in page included.
    if (req.headers['service-worker']) { res.writeHead(403); return res.end(); }
    const from = url.pathname === PATH ? null : realFromProxyUrl(req.headers.referer);
    const signedIn = authorized(req);
    if (AUTH_ON && url.pathname === '/login' && !(signedIn && from)) return await login(req, res);
    if (!signedIn) {
      if (req.method === 'GET') { res.writeHead(302, { Location: '/login' }); return res.end(); }
      res.writeHead(401, { 'content-type': 'text/plain' });
      return res.end('Login required');
    }
    // A request that slipped past rewriting (say /img/a.png from a script): send it back through.
    if (from) {
      res.writeHead(307, { Location: PREFIX + encodeURIComponent(new URL(req.url, from).href) });
      return res.end();
    }
    if (url.pathname === '/') {
      getJar(req, res); // set the session before pages start making parallel requests
      res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
      return res.end(LANDING);
    }
    if (url.pathname === '/go') return go(url, res);
    if (url.pathname === PATH) return await proxy(req, res, url);
    res.writeHead(404, { 'content-type': 'text/plain' });
    res.end('Not found');
  } catch (err) {
    if (err.name !== 'AbortError') console.error(req.url, err); // a cancelled request is normal
    page(res, 502, String(err.cause?.message || err.message || err));
  }
}).listen(PORT, HOST, () => console.log(`Relay running on http://${HOST}:${PORT}`));
