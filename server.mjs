// Archer Survival online: one small server that hands out the web build and passes messages between the
// players of a room. It keeps no accounts and stores nothing but reports of bad chat, in its log; the match itself runs in the browsers.
//
//   node server/server.mjs            (PORT, default 8787; WEB = folder of the web build, default ../build/web)
//
// A browser opens  ws(s)://<host>/ws?v=KIND&room=CODE  (no code = a new room with a code the relay makes up), or  ...?v=KIND&arena=1
// for the endless brawl: a room that is never shut, where hands come and go while the match runs.
// KIND = the kind of machine ("web", "windows", ...): only machines of one kind are put together, because
// different kinds do not round numbers alike and could not step the very same match.
//   relay -> client   {"f":0,"m":{"k":"hi","id":3,"room":"AB12","ids":[1,3]}}   you are in
//                     {"f":0,"m":{"k":"join","id":4}}  {"f":0,"m":{"k":"left","id":1}}       others come and go
//                     {"f":0,"m":{"k":"busy"}}                                              the room is full or playing
//   client -> relay   any JSON object; it is passed on to the others in the room as {"f":<sender id>,"m":<object>}
//                     (with "to":<id> only to that one).
//                     {"k":"kick","id":n} from the one who came first: hand n is told {"k":"out"} and let go.
//                     {"k":"report","id":n,"s":words}: hand n is told on. Nobody else hears of it; it is written to the
//                     log with what n said last, and n's chat goes no further once REPORTS others told on them.
//                     The one who told gets {"k":"told"}.
//                     {"k":"go",...} marks the room as playing (nobody else gets in, and whoever goes silent for
//                     SILENT ms is dropped so the others are not left waiting); {"k":"over"} opens it again.
// Messages are handled one at a time and handed to everyone in the same order.
import http from "node:http";
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const PORT = Number(process.env.PORT || 8787);
const HERE = path.dirname(fileURLToPath(import.meta.url));
const WEB = path.resolve(process.env.WEB || path.join(HERE, "..", "build", "web"));
const MAX = 6;            // hands in one room (bots fill the rest of the ten)
const MAX_ARENA = 8;      // hands in one endless brawl (two of the ten seats always stay bots)
const SILENT = 6000;      // ms without a word, while a match runs
const MAX_MSG = 60000;    // bytes in one message (a running match handed to a newcomer comes in pieces of 24000 letters)
const MAX_ROOMS = 500;
const MAX_HANDS = 1000;   // on the whole server
const SAID = 8;           // lines of chat remembered of each hand while they are in, for a report
const REPORTS = 2;        // so many different hands of the room, and one is not heard any more
let hands = 0, sent = 0;
const MIME = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".wasm": "application/wasm", ".pck": "application/octet-stream",
  ".png": "image/png", ".ico": "image/x-icon", ".json": "application/json", ".css": "text/css", ".svg": "image/svg+xml" };

const rooms = new Map();  // kind:code -> {key, code, v, arena, playing, next, clients: Map(id -> client)}

// The scores of the endless trial. Kept in memory only: a free host forgets them when it sleeps, so whoever asks also
// hands over the rows it saw last and the board fills up again. A row = {id, nm, ch, s, sec, lv, won}; the id a game
// sends as "me" is its own secret, and the board shows only a hash of it.
//   POST /score {"me":row?,"rows":[rows seen last]}  ->  {"rows":[the best 50]}
const BOARD_KEEP = 300, BOARD_SHOW = 50, BOARD_BODY = 16000;
const board = new Map();
const asked = new Map();   // address -> how often it asked in this minute
const num = (v, lo, hi) => (Number.isFinite(v) ? Math.min(hi, Math.max(lo, Math.floor(v))) : lo);
export function boardRow(q, own) {
  if (!q || typeof q !== "object") return null;
  const id = String(q.id || "").replace(/[^a-z0-9]/g, "").slice(0, 24);
  const r = { id: own ? "h" + crypto.createHash("sha256").update(id).digest("hex").slice(0, 16) : id,
    nm: String(q.nm || "").replace(/[^A-Za-z0-9]/g, "").slice(0, 16), ch: num(q.ch, 0, 4), s: num(q.s, 0, 999999), sec: num(q.sec, 0, 5999),
    lv: num(q.lv, 1, 999), won: q.won === true };
  if (id.length < 8 || r.s <= 0 || (!own && id[0] !== "h")) return null;
  if (r.s > r.sec * 130 + (r.won ? 25000 : 2000) || (r.won && r.sec < 1800)) return null;   // more than the time allows
  return r;
}
function boardAdd(r) { const o = r && board.get(r.id); if (r && (!o || o.s < r.s)) board.set(r.id, r); }
function boardTop(n) { return [...board.values()].sort((a, b) => b.s - a.s).slice(0, n); }
function score(req, res) {
  const head = { "content-type": "application/json", "access-control-allow-origin": "*", "cache-control": "no-store" };
  if (req.method !== "POST") { res.writeHead(405, head); res.end("{}"); return; }
  const from = String(req.headers["x-forwarded-for"] || req.socket.remoteAddress || "").split(",")[0];
  const n = (asked.get(from) || 0) + 1;
  asked.set(from, n);
  if (n > 30) { res.writeHead(429, head); res.end("{}"); req.resume(); return; }
  let body = "";
  req.setEncoding("utf8");
  req.on("data", (d) => { body += d; if (body.length > BOARD_BODY) req.destroy(); });
  req.on("error", () => {});
  req.on("end", () => {
    let m;
    try { m = JSON.parse(body); } catch { m = null; }
    let you = "";
    if (m && typeof m === "object") {
      if (Array.isArray(m.rows)) for (const q of m.rows.slice(0, 50)) boardAdd(boardRow(q, false));
      const me = boardRow(m.me, true);
      if (me) { you = me.id; boardAdd(me); }
      if (board.size > BOARD_KEEP) { const keep = boardTop(BOARD_KEEP - 50); board.clear(); for (const r of keep) board.set(r.id, r); }
    }
    const out = JSON.stringify({ you, rows: boardTop(BOARD_SHOW) });
    sent += out.length;
    res.writeHead(200, head);
    res.end(out);
  });
}
setInterval(() => asked.clear(), 60000).unref();

const server = http.createServer((req, res) => {
  let p;
  try { p = decodeURIComponent(new URL(req.url, "http://x").pathname); } catch { res.writeHead(400); res.end(); return; }   // (a crooked address must not stop the server)
  if (p === "/health") {   // how many rooms and hands there are, and how much was sent since the start (a free host counts it)
    res.writeHead(200, { "content-type": "text/plain" });
    res.end("ok rooms " + rooms.size + " hands " + hands + " sent " + (sent / 1e6).toFixed(2) + " MB");
    return;
  }
  if (p === "/score") { score(req, res); return; }
  if (p.endsWith("/")) p += "index.html";
  const file = path.join(WEB, p);
  if (!file.startsWith(WEB + path.sep) || !fs.existsSync(file) || !fs.statSync(file).isFile()) { res.writeHead(404); res.end("not found"); return; }
  res.writeHead(200, { "content-type": MIME[path.extname(file)] || "application/octet-stream", "cache-control": "no-cache" });
  fs.createReadStream(file).pipe(res);
});

server.on("upgrade", (req, sock) => {
  let url;
  try { url = new URL(req.url, "http://x"); } catch { sock.destroy(); return; }
  const key = req.headers["sec-websocket-key"];
  if (url.pathname !== "/ws" || !key || hands >= MAX_HANDS) { sock.destroy(); return; }
  hands++;
  sock.once("close", () => { hands--; });
  sock.on("error", () => sock.destroy());
  sock.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: " +
    crypto.createHash("sha1").update(key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").digest("base64") + "\r\n\r\n");
  sock.setNoDelay(true);
  const c = { sock, buf: Buffer.alloc(0), id: 0, room: null, last: Date.now(), parts: [], n: 0, n0: Date.now(), nm: "", said: [], by: new Set(), told: 0 };
  const v = (url.searchParams.get("v") || "").toLowerCase().replace(/[^a-z0-9]/g, "").slice(0, 8) || "x";
  enter(c, (url.searchParams.get("room") || "").toUpperCase().replace(/[^A-Z0-9]/g, "").slice(0, 8), v, url.searchParams.get("arena") === "1");
  sock.on("data", (d) => { c.buf = Buffer.concat([c.buf, d]); if (c.buf.length > 1 << 18) return drop(c); frames(c); });
  sock.on("close", () => leave(c));
  sock.on("error", () => leave(c));
});

function send(c, obj) {
  if (c.sock.destroyed) return;
  const data = Buffer.from(JSON.stringify(obj));
  const head = data.length < 126 ? Buffer.from([0x81, data.length]) : Buffer.from([0x81, 126, data.length >> 8, data.length & 255]);
  sent += head.length + data.length;
  c.sock.write(Buffer.concat([head, data]));   // (what the relay sends stays well under 64 KiB)
}

function drop(c) { c.sock.destroy(); leave(c); }

function enter(c, code, v, arena) {
  if (arena) code = "";
  let room = arena ? [...rooms.values()].find((r) => r.arena && r.v === v && r.clients.size < MAX_ARENA)
    : code ? rooms.get(v + ":" + code) : undefined;
  if (!room) {
    if (rooms.size >= MAX_ROOMS) { send(c, { f: 0, m: { k: "busy" } }); c.sock.end(); return; }
    if (!code) do { code = (arena ? "A" : "P") + crypto.randomBytes(3).toString("hex").toUpperCase(); } while (rooms.has(v + ":" + code));
    room = { key: v + ":" + code, code, v, arena, playing: false, next: 1, clients: new Map(), gone: new Map() };
    rooms.set(room.key, room);
  } else if (!room.arena && (room.playing || room.clients.size >= MAX)) { send(c, { f: 0, m: { k: "busy" } }); c.sock.end(); return; }
  c.room = room;
  c.id = room.next++;
  for (const o of room.clients.values()) send(o, { f: 0, m: { k: "join", id: c.id } });
  room.clients.set(c.id, c);
  send(c, { f: 0, m: { k: "hi", id: c.id, room: room.code, arena: room.arena, ids: [...room.clients.keys()] } });
}

function leave(c) {
  const room = c.room;
  if (!room) return;
  c.room = null;
  room.clients.delete(c.id);
  room.gone.set(c.id, c);                     // who says something bad and runs can still be told on
  if (room.gone.size > 10) room.gone.delete(room.gone.keys().next().value);
  c.buf = Buffer.alloc(0);
  for (const o of room.clients.values()) send(o, { f: 0, m: { k: "left", id: c.id } });
  if (room.clients.size === 0) rooms.delete(room.key);
}

// Somebody tells on hand m.id. What is written down is what the relay itself heard, not what the teller claims.
function report(c, m) {
  const o = c.room.clients.get(m.id) || c.room.gone.get(m.id);
  if (!o || o === c || ++c.told > 20) return;
  send(c, { f: 0, m: { k: "told" } });
  if (o.by.has(c.id)) return;
  o.by.add(c.id);
  const s = String(m.s || "").slice(0, 60);
  console.log("REPORT " + JSON.stringify({ at: new Date().toISOString(), room: c.room.code, name: o.nm, words: o.said.includes(s) ? s : "", said: o.said,
    by: c.nm, count: o.by.size, muted: o.by.size >= REPORTS }));
}

function frames(c) {
  for (;;) {
    const b = c.buf;
    if (b.length < 2) return;
    const op = b[0] & 15, masked = b[1] & 128;
    let len = b[1] & 127, at = 2;
    if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); at = 4; }
    else if (len === 127) return drop(c);
    if (!masked || len > MAX_MSG) return drop(c);
    if (b.length < at + 4 + len) return;
    const mask = b.subarray(at, at + 4), data = Buffer.from(b.subarray(at + 4, at + 4 + len));
    for (let i = 0; i < len; i++) data[i] ^= mask[i & 3];
    c.buf = b.subarray(at + 4 + len);
    if (op === 8) return drop(c);
    if (op === 9) { c.sock.write(Buffer.concat([Buffer.from([0x8a, data.length]), data])); continue; }
    if (op !== 1 && op !== 0) continue;
    c.parts.push(data);
    if (!(b[0] & 128)) continue;               // more pieces of this message to come
    const text = Buffer.concat(c.parts).toString("utf8");
    c.parts = [];
    if (text.length > MAX_MSG) return drop(c);
    let m;
    try { m = JSON.parse(text); } catch { return drop(c); }
    if (!m || typeof m !== "object" || Array.isArray(m) || !c.room) continue;
    c.last = Date.now();
    if (c.last - c.n0 > 2000) { c.n0 = c.last; c.n = 0; }
    if (++c.n > 400) return drop(c);           // far more than a match ever sends (about 61 a second)
    if (m.k === "left" || m.k === "join" || m.k === "hi" || m.k === "busy" || m.k === "closed" || m.k === "out") continue;   // only the relay says these
    if (c.room.arena && (m.k === "go" || m.k === "over")) continue;   // an endless brawl is never started or over
    if (m.k === "report") { report(c, m); continue; }
    if ((m.k === "me" || m.k === "sit?") && typeof m.nm === "string") c.nm = m.nm.replace(/[^A-Za-z0-9]/g, "").slice(0, 16);
    if (m.k === "say") {
      if (c.by.size >= REPORTS) continue;      // told on by enough of them
      c.said.push(String(m.s || "").slice(0, 60));
      if (c.said.length > SAID) c.said.shift();
    }
    if (m.k === "kick") {                      // the host shows somebody out; the others hear that they left
      const o = c.room.clients.get(m.id);
      if (!c.room.arena && !c.room.playing && o && o !== c && c.id === Math.min(...c.room.clients.keys())) {
        send(o, { f: 0, m: { k: "out" } });
        leave(o);
        setTimeout(() => o.sock.destroy(), 500);   // (time for the word to arrive)
      }
      continue;
    }
    if (Number.isInteger(m.to)) {              // for one of the room only (a match handed to a newcomer)
      const o = c.room.clients.get(m.to);
      if (o && o !== c) send(o, { f: c.id, m });
      continue;
    }
    if (m.k === "go") {                        // only the one who came first starts the match
      if (c.id !== Math.min(...c.room.clients.keys())) continue;
      c.room.playing = true;
      for (const o of c.room.clients.values()) o.last = Date.now();
    }
    if (m.k === "over") c.room.playing = false;
    for (const o of c.room.clients.values()) if (o !== c) send(o, { f: c.id, m });
  }
}

setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) if (room.playing || room.arena) for (const c of [...room.clients.values()]) if (now - c.last > SILENT) drop(c);
}, 1000);

server.listen(PORT, () => console.log("listening on " + PORT + " · web build: " + WEB));
