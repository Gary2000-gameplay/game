// 線上對戰（房間碼）：兩邊各自跑同一份規則，只傳「點擊」；暗棋身分用交換加密，翻到才揭曉。
import {initializeApp} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-app.js";
import {getAuth, signInAnonymously, setPersistence, browserSessionPersistence} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-auth.js";
import {getDatabase, ref, get, set, onValue, runTransaction, onDisconnect, remove} from "https://www.gstatic.com/firebasejs/10.14.1/firebase-database.js";

const app = initializeApp({
  apiKey: "AIzaSyAXfXx2FBOuEtQA9URZdmdbLZLRRycqGNk",
  authDomain: "xiangqi-gary2000.firebaseapp.com",
  databaseURL: "https://xiangqi-gary2000-default-rtdb.firebaseio.com",
  projectId: "xiangqi-gary2000", appId: "1:867819695543:web:fb1dc680564144be030c32"});
const auth = getAuth(app), db = getDatabase(app);
const $ = id => document.getElementById(id);
const ORDER = ['general','advisor','elephant','chariot','horse','cannon','soldier'];
const OKMODES = ['normal', 'water', 'guard'];

let me = null, code = null, role = null, G = {}, M = null, P = null, N = 32;
const sent = {}, waiters = [];
let seedHex = null, seedReady = false, started = false, nextIn = 1, sendN = 0, pumping = false;
const mk = r => r + 'm';
const W = (path, v) => set(ref(db, 'mp/' + code + '/' + path), v);
const mine = () => G[mk(role)] || {};
const theirs = () => G[mk(role === 'a' ? 'b' : 'a')] || {};
const olMsg = t => { const e = $('olMsg'); if (e) e.textContent = t; };
async function once(name, fn) { if (sent[name]) return; sent[name] = 1; try { await fn(); } catch (e) { console.error(name, e); olMsg('錯誤(' + name + ')：' + (e.code || e.message)); } }
const waitG = pred => new Promise(res => { if (pred()) res(); else waiters.push({pred, res}); });
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function sha256(s) { const b = await crypto.subtle.digest('SHA-256', new TextEncoder().encode(s)); return [...new Uint8Array(b)].map(x => x.toString(16).padStart(2, '0')).join(''); }
const rndHex = n => [...crypto.getRandomValues(new Uint8Array(n))].map(x => x.toString(16).padStart(2, '0')).join('');
function mulberry(a) { return () => { a |= 0; a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

function idList(mode) {
  const l = [];
  for (const color of ['red', 'black']) for (const t of ORDER) for (let i = 0; i < COUNT[t]; i++) if (!(mode === 'guard' && t === 'general')) l.push({color, type: t});
  return l;
}

// ---------- 引擎掛勾 ----------
ON.Need = class extends Error { constructor(r, c) { super('need'); this.r = r; this.c = c; } };
ON.humanTurn = () => !gameOver && !busy && !ON.pending && (ON.remote || ON.myTurn());
ON.hideAim = () => !ON.myTurn();
ON.myTurn = () => firstFlipDone ? current === ON.myColor : ON.role === ON.firstFlipper;
ON.canAct = () => !gameOver && !busy && !ON.pending && !ON.applying && ON.myTurn();
ON.makePieces = () => {
  ON.n = 0; ON.pieceBySlot = []; ON.slotCell = [];
  return Array.from({length: N}, () => ({type: 'soldier', color: 'red', faceUp: false, stunned: 0, talent: 0, limit: 0, unk: true}));
};
ON.cellSlot = (r, c, p) => { p.slot = ON.n++; ON.pieceBySlot[p.slot] = p; ON.slotCell[p.slot] = [r, c]; };
ON.alive = (color, type) => {
  let n = 0;
  for (const p of allPieces()) if (p.color === color && p.type === type && (p.faceUp || !p.unk)) n++;
  return n + ((ON.total[color + type] | 0) - (ON.rev[color + type] | 0));
};

function dryNeeds(fn) {
  const sn = snapF(), s0 = sim, fr = fullRec.length, ll = logLines.length; sim = true;
  try { fn(); return null; }
  catch (e) { if (e instanceof ON.Need) return e; throw e; }
  finally { sim = s0; restF(sn); fullRec.length = fr; logLines.length = Math.min(logLines.length, ll); }
}
async function revealSlot(j) {
  if (ON.ids[j] === undefined) {
    await once('k' + j, () => W(mk(role) + '/k' + j, P.myKey(j)));
    await waitG(() => G.am && G.bm && G.am['k' + j] && G.bm['k' + j]);
    const id = M.open(P.C, j, G.am['k' + j], G.bm['k' + j]);
    if (id < 0) { setStatus('對手給的鑰匙無效，疑似作弊！'); throw new Error('cheat'); }
    ON.ids[j] = id;
  }
  const p = ON.pieceBySlot[j];
  if (p && p.unk) { const info = ON.idList[ON.ids[j]]; p.type = info.type; p.color = info.color; p.unk = false; ON.rev[info.color + info.type] = (ON.rev[info.color + info.type] | 0) + 1; }
}
function prepare(fn, then) {
  const first = dryNeeds(fn);
  if (!first) { then(); return; }
  ON.pending = true; const id = gameId, t0 = Date.now();
  const tick = setInterval(() => { const s = Math.round((Date.now() - t0) / 1000); setStatus(s > 15 ? '對手沒有回應（可能已離線）…已等 ' + s + ' 秒' : '翻牌中…等待雙方交換鑰匙（' + s + ' 秒）'); }, 1000);
  setStatus('翻牌中…等待雙方交換鑰匙');
  (async () => {
    for (let need = first; need; need = dryNeeds(fn)) {
      const p = board[need.r][need.c];
      await revealSlot(p.slot);
    }
  })().then(() => { clearInterval(tick); ON.pending = false; if (id === gameId) then(); }, e => { clearInterval(tick); console.error(e); });
}
function installWrappers() {
  const _ex = executeAction, _df = doFlip, _fg = finishGame, _et = endTurn;
  globalThis.executeAction = (a, u, rv) => { if (!ON.active || rv) return _ex(a, u, rv); prepare(() => a.run(), () => _ex(a, u, rv)); };
  globalThis.doFlip = (r, c) => {
    if (!ON.active) return _df(r, c);
    prepare(() => reveal(r, c), () => {
      const was = firstFlipDone; _df(r, c);
      if (!was && firstFlipDone) { const col = board[r][c].color; ON.myColor = ON.role === ON.firstFlipper ? col : opp(col); updateTurnBanner(); }
    });
  };
  const _ub = updateButtons, _ss = setStatus;
  globalThis.updateButtons = () => {
    _ub();
    if (ON.active && !ON.remote && ON.hideAim()) {
      for (const id of ['btnUlt', 'btnLimit', 'btnEnd', 'btnCancel']) { const e = $(id); if (e) { e.disabled = true; e.classList.remove('on'); } }
      $('btnUlt').textContent = `使用大招 (${ULT_COST}點)`;
    }
  };
  globalThis.setStatus = msg => _ss(ON.active && !gameOver && ON.hideAim() && firstFlipDone ? '對手回合…' : msg);
  globalThis.finishGame = (msg, winner) => { _fg(msg, winner); if (ON.active && !ON.noAudit) audit(); bar(); };
  globalThis.endTurn = () => { _et(); if (ON.active) afterTurn(); };
}

// ---------- 輸入事件 ----------
function send(ev) { sendN++; W(mk(role) + '/e' + sendN, JSON.stringify(ev)); }
function installInputs() {
  const bd = $('board');
  bd.addEventListener('click', e => {
    if (!ON.active || ON.replaying) return;
    const cell = e.target.closest('.cell'); if (!cell) return;
    if (!ON.canAct()) { e.stopPropagation(); return; }
    const idx = [...bd.children].indexOf(cell);
    send({t: 'c', r: Math.floor(idx / COLS), c: idx % COLS});
  }, true);
  for (const [id, t] of [['btnUlt', 'u'], ['btnLimit', 'l'], ['btnEnd', 'e'], ['btnCancel', 'x']]) {
    $(id).addEventListener('click', e => {
      if (!ON.active || ON.replaying) return;
      if (!ON.canAct()) { e.stopImmediatePropagation(); return; }
      send({t});
    }, true);
  }
}
function applyEvent(ev) {
  ON.remote = true; ON.replaying = true; ON.applying = true;
  try {
    if (ev.t === 'c') onCellClick(ev.r, ev.c);
    else { updateButtons(); $({u: 'btnUlt', l: 'btnLimit', e: 'btnEnd', x: 'btnCancel'}[ev.t]).click(); }
  } finally { ON.remote = false; ON.replaying = false; ON.applying = false; updateButtons(); }
}
const idle = () => !busy && !ON.pending && !ON.applying;
async function pump() {
  if (pumping) return; pumping = true;
  try {
    for (;;) {
      const raw = theirs()['e' + nextIn]; if (!raw) break;
      let ev; try { ev = JSON.parse(raw); } catch (e) { ev = null; }
      const ok = ev && ['c', 'u', 'l', 'e', 'x', 'r'].includes(ev.t) && (ev.t !== 'c' || (Number.isInteger(ev.r) && Number.isInteger(ev.c) && inBound(ev.r, ev.c)));
      while (!idle()) await sleep(25);
      if (gameOver) break;
      ON.lastAct = Date.now();
      if (ok && ev.t === 'r') { ON.noAudit = false; finishGame('對手投降了', ON.myColor || 'draw'); }
      else if (ok) applyEvent(ev);
      nextIn++;
      await sleep(0);
    }
  } finally { pumping = false; }
}

// ---------- 同步檢查 / 稽核 ----------
function afterTurn() {
  ON.lastAct = Date.now();
  const h = [...(boardKey() + current + turnNo)].reduce((a, ch) => (a * 31 + ch.charCodeAt(0)) >>> 0, 7).toString(16);
  if (ON.hashes[turnNo] === undefined) { ON.hashes[turnNo] = h; once('h' + turnNo, () => W(mk(role) + '/h' + turnNo, h)); }
  checkHashes();
}
function checkHashes() {
  for (const n in ON.hashes) { const t = theirs()['h' + n]; if (t && t !== ON.hashes[n] && !ON.warned) { ON.warned = true; ON.noAudit = true; addLog('⚠ 雙方盤面不一致（第 ' + n + ' 回合）！'); if (!gameOver) finishGame('⚠ 雙方盤面不一致，對局中止（可能有人作弊或程式出錯）', 'draw'); } }
}
async function audit() {
  for (let j = 0; j < N; j++) once('k' + j, () => W(mk(role) + '/k' + j, P.myKey(j)));
  await waitG(() => { for (let j = 0; j < N; j++) if (!(G.am && G.am['k' + j] && G.bm && G.bm['k' + j])) return false; return true; });
  const KA = [], KB = []; for (let j = 0; j < N; j++) { KA.push(G.am['k' + j]); KB.push(G.bm['k' + j]); }
  const ok = M.audit(P.C, KA, KB);
  addLog(ok ? '稽核通過：開局排列合法，沒有人作弊' : '⚠ 稽核失敗：有人作弊！');
  if (!ok) return;
  const sym2 = id => SYM[ON.idList[id].color][ON.idList[id].type];
  const grid = Array.from({length: ROWS}, (_, r) => Array.from({length: COLS}, (_, c) => isWater(r, c) ? '～' : '．'));
  ON.genInit.forEach(g => { grid[g.r][g.c] = SYM[g.color].general; });
  for (let j = 0; j < N; j++) { const [r, c] = ON.slotCell[j]; grid[r][c] = sym2(M.open(P.C, j, KA[j], KB[j])); }
  let o = '　x：' + [...Array(COLS).keys()].join('  ') + '\n';
  for (let r = 0; r < ROWS; r++) o += 'y' + r + '：' + grid[r].join(' ') + '\n';
  initLayout = o.trimEnd();
}

// ---------- 大廳與連線 ----------
setPersistence(auth, browserSessionPersistence).catch(() => {}).then(() => signInAnonymously(auth)).then(c => { me = c.user.uid; olMsg('已連線，可以隨機配對或建立／加入房間'); $('olCreate').disabled = false; $('olJoin').disabled = false; $('olRandom').disabled = false; })
  .catch(e => olMsg('連線失敗：' + (e.code || e.message)));

$('olCreate').onclick = async () => {
  if (!OKMODES.includes(gameMode)) { olMsg('這個模式還不支援線上對戰'); return; }
  for (let i = 0; i < 5; i++) {
    code = String(Math.floor(Math.random() * 9000) + 1000);
    try { await set(ref(db, 'mp/' + code + '/a'), me); role = 'a'; await W('am/mode', gameMode); begin(); return; } catch (e) { if (i === 4) olMsg('建立失敗：' + (e.code || e.message)); }
  }
};
$('olJoin').onclick = async () => {
  const c = $('olCode').value.trim(); if (!/^\d{4}$/.test(c)) { olMsg('房間碼是 4 位數字'); return; }
  try {
    const s = await get(ref(db, 'mp/' + c));
    if (!s.exists()) { olMsg('找不到房間'); return; }
    const g = s.val(); code = c;
    if (g.a === me && !g.b) { olMsg('這是你自己建立的房間。請用另一個瀏覽器（或無痕視窗）加入。'); return; }
    if (g.a === me) role = 'a'; else if (g.b === me) role = 'b';
    else if (g.b) { olMsg('房間已滿'); return; }
    else { await set(ref(db, 'mp/' + c + '/b'), me); role = 'b'; }
    begin();
  } catch (e) { olMsg('加入失敗：' + (e.code || e.message)); }
};
// ---------- 隨機配對（只限一般大招版）----------
let waitTimer = null, unsubMatch = null;
const STALE = 45000;
function stopWaiting() { if (waitTimer) { clearInterval(waitTimer); waitTimer = null; } if (unsubMatch) { unsubMatch(); unsubMatch = null; } }
async function leaveQueue() {
  stopWaiting();
  try { onDisconnect(ref(db, 'lobby/waiting')).cancel(); } catch (e) {}
  try { await runTransaction(ref(db, 'lobby/waiting'), cur => (cur && cur.uid === me) ? null : cur); } catch (e) {}
}
$('olRandom').onclick = async () => {
  const btn = $('olRandom');
  if (waitTimer) { await leaveQueue(); btn.textContent = '隨機配對'; $('olCreate').disabled = false; $('olJoin').disabled = false; olMsg('已取消配對'); return; }
  if (gameMode !== 'normal') { olMsg('隨機配對目前只開放一般大招版'); return; }
  $('olCreate').disabled = true; $('olJoin').disabled = true; btn.disabled = true;
  try {
    let opp = null;
    const wref = ref(db, 'lobby/waiting');
    await runTransaction(wref, cur => {
      opp = null;
      if (cur && typeof cur.uid === 'string' && cur.uid !== me && Date.now() - (cur.t || 0) < STALE) { opp = cur.uid; return null; }
      return {uid: me, t: Date.now()};
    });
    if (opp) {                                   // 我配到別人：我開房，通知對方來加入
      for (let i = 0; i < 5; i++) {
        code = String(Math.floor(Math.random() * 9000) + 1000);
        try { await set(ref(db, 'mp/' + code + '/a'), me); role = 'a'; await W('am/mode', 'normal'); await set(ref(db, 'matches/' + opp), code); btn.disabled = false; begin(); return; } catch (e) { if (i === 4) throw e; }
      }
    }
    btn.disabled = false; btn.textContent = '取消配對';
    olMsg('配對中…等另一位玩家按「隨機配對」（不用關掉這頁）');
    onDisconnect(wref).remove();
    waitTimer = setInterval(() => runTransaction(wref, cur => (cur && cur.uid === me) ? {uid: me, t: Date.now()} : undefined).catch(() => {}), 15000);
    unsubMatch = onValue(ref(db, 'matches/' + me), async snap => {
      const c = snap.val();
      if (typeof c !== 'string' || !/^\d{4}$/.test(c)) return;
      stopWaiting(); try { onDisconnect(wref).cancel(); } catch (e) {}
      try { await remove(ref(db, 'matches/' + me)); } catch (e) {}
      try {
        const s = await get(ref(db, 'mp/' + c));
        if (!s.exists() || s.val().b) { olMsg('配對失敗，請再按一次'); btn.textContent = '隨機配對'; btn.disabled = false; $('olCreate').disabled = false; $('olJoin').disabled = false; return; }
        code = c; await set(ref(db, 'mp/' + c + '/b'), me); role = 'b'; btn.disabled = false; begin();
      } catch (e) { olMsg('配對失敗：' + (e.code || e.message)); }
    });
  } catch (e) { olMsg('配對失敗：' + (e.code || e.message)); btn.disabled = false; $('olCreate').disabled = false; $('olJoin').disabled = false; }
};

function begin() {
  $('olRandom').disabled = true;
  $('olCreate').disabled = true; $('olJoin').disabled = true;
  olMsg(role === 'a' ? '房間碼：' + code + '　（把房間碼告訴朋友）等待對手加入…' : '已加入房間 ' + code + '，準備中…');
  unsubRoom = onValue(ref(db, 'mp/' + code), s => { G = s.val() || {}; for (let i = waiters.length - 1; i >= 0; i--) if (waiters[i].pred()) { waiters[i].res(); waiters.splice(i, 1); } if (ON.active) { pump(); checkHashes(); } step(); bar(); rematchCheck(); });
  const pr = ref(db, 'mp/' + code + '/pres/' + role);
  set(pr, true).catch(() => {}); try { onDisconnect(pr).set(false); } catch (e) {}
  try { unsubConn && unsubConn(); unsubConn = onValue(ref(db, '.info/connected'), s => { if (s.val() === true) { set(pr, true).catch(() => {}); try { onDisconnect(pr).set(false); } catch (e) {} } }); } catch (e) {}
  if (role === 'a' && !ON.active) { const cp = $('olCopy'); cp.style.display = ''; cp.onclick = async () => { const url = location.origin + location.pathname + '?room=' + code + '&mode=' + gameMode; try { await navigator.clipboard.writeText(url); cp.textContent = '已複製'; } catch (e) { olMsg('邀請連結：' + url); } }; }
}
let unsubRoom = null, unsubConn = null;
function step() {
  if (started || !G.b) return;
  const mode = (G.am || {}).mode;
  if (!OKMODES.includes(mode)) return;
  if (!seedHex) { seedHex = rndHex(16); once('sc', async () => W(mk(role) + '/sc', await sha256(seedHex))); }
  if (!M) { N = mode === 'guard' ? 30 : 32; M = MP.make(N); P = new M.Player(role); }
  olMsg('準備中…洗牌與雙方亂數同步');
  if (G.am && G.bm && G.am.sc && G.bm.sc) once('sd', () => W(mk(role) + '/sd', seedHex));
  if (!seedReady && G.am && G.bm && G.am.sd && G.bm.sd) {
    Promise.all([sha256(G.am.sd), sha256(G.bm.sd)]).then(([ha, hb]) => {
      if (ha !== G.am.sc || hb !== G.bm.sc) { olMsg('⚠ 亂數驗證失敗，對手可能作弊'); return; }
      seedReady = true; step();
    });
  }
  if (role === 'a') {
    once('s1', async () => W('am/L1', P.step1()));
    if (theirs().L2) once('s3', async () => W('am/L3', P.step3(theirs().L2)));
    if (theirs().L4 && !P.C) P.setBoard(theirs().L4);
  } else {
    if (theirs().L1) once('s2', async () => W('bm/L2', P.step2(theirs().L1)));
    if (theirs().L3) once('s4', async () => { const L4 = P.step4(theirs().L3); P.setBoard(L4); await W('bm/L4', L4); });
  }
  if (P.C && seedReady && !started) { started = true; startGame(mode); }
}

function startGame(mode) {
  const sa = G.am.sd, sb = G.bm.sd; let seed = 0;
  for (let i = 0; i < 8; i++) seed = (seed * 16 + (parseInt(sa[i], 16) ^ parseInt(sb[i], 16))) >>> 0;
  const prng = mulberry(seed);
  gameMode = mode;
  Object.assign(ON, {active: true, role, mode, idList: idList(mode), ids: {}, rev: {}, total: {}, hashes: {}, myColor: null, pending: false, remote: false, replaying: false, applying: false, warned: false, genInit: [], noAudit: false, switching: false, lastAct: Date.now()});
  for (const i of ON.idList) ON.total[i.color + i.type] = (ON.total[i.color + i.type] | 0) + 1;
  RNG = prng;
  if (!ON.installed) { ON.installed = true; installWrappers(); installInputs(); }
  for (const id of ['homeView', 'modeView']) $(id).style.display = 'none';
  $('gameView').style.display = '';
  $('modeTitle').textContent = MODE_INFO[mode].name; $('gameTitle').textContent = '大招版象棋　' + MODE_INFO[mode].name + '（線上）';
  newGame(false);
  ON.firstFlipper = prng() < 0.5 ? 'a' : 'b';
  RNG = Math.random;
  for (let r = 0; r < ROWS; r++) for (let c = 0; c < COLS; c++) { const p = board[r][c]; if (p && p.faceUp) ON.genInit.push({r, c, color: p.color}); }
  for (const id of ['btnNew', 'btnVsAI', 'btn2P']) { const e = $(id); if (e) e.style.display = 'none'; }
  const bb = $('btnBack'); if (bb) bb.replaceWith(Object.assign(bb.cloneNode(true), {onclick: () => location.reload()}));
  makeBar(); bar();
  addLog('線上對戰開始（版本 v6）：你是玩家 ' + role.toUpperCase() + '，房間 ' + code);
  setStatus(ON.role === ON.firstFlipper ? '你先翻棋：翻一子決定你的顏色' : '等對手先翻棋…');
  updateTurnBanner();
  pump();
}

// ---------- 連線列：房間、顏色、對手狀態、投降、再來一局 ----------
let offSince = null;
const oppRole = () => role === 'a' ? 'b' : 'a';
function makeBar() {
  if ($('olBar')) { $('olAgain').textContent = '再來一局'; $('olAgain').disabled = false; return; }
  const d = document.createElement('div'); d.id = 'olBar'; d.className = 'note';
  d.style.cssText = 'margin:6px auto;display:flex;gap:8px;flex-wrap:wrap;align-items:center;justify-content:center';
  d.innerHTML = '<span id="olInfo"></span><button class="btn btn-danger" id="olResign">投降</button><button class="btn btn-gold" id="olClaim" style="display:none">宣告我獲勝（對手超時／離線）</button><button class="btn btn-primary" id="olAgain" style="display:none">再來一局</button><button class="btn btn-secondary" id="olLeave">離開</button>';
  $('gameView').insertBefore(d, $('gameView').firstChild);
  $('olLeave').onclick = () => location.reload();
  $('olResign').onclick = () => {
    if (gameOver || !confirm('確定要投降嗎？')) return;
    sendN++; W(mk(role) + '/e' + sendN, JSON.stringify({t: 'r'}));
    ON.noAudit = false; finishGame('你投降了', ON.myColor ? opp(ON.myColor) : 'draw');
  };
  $('olClaim').onclick = () => { ON.noAudit = true; finishGame((offSince ? '對手已離線' : '對手超時') + '，你獲勝', ON.myColor || 'draw'); };
  $('olAgain').onclick = () => { $('olAgain').disabled = true; $('olAgain').textContent = '等待對手同意…'; once('rm', () => W(mk(role) + '/rm', '1')); };
  setInterval(bar, 1000);
}
function bar() {
  const b = $('olBar'); if (!b) return;
  const on = (G.pres || {})[oppRole()] !== false;
  if (!on) { if (!offSince) offSince = Date.now(); } else offSince = null;
  const off = offSince ? Math.round((Date.now() - offSince) / 1000) : 0;
  const col = ON.myColor ? (ON.myColor === 'red' ? '紅方' : '黑方') : '（翻棋後決定）';
  $('olInfo').textContent = '房間 ' + code + '　你是 ' + col + '　對手：' + (on ? '在線' : '離線 ' + off + ' 秒');
  const idleSec = Math.round((Date.now() - (ON.lastAct || Date.now())) / 1000);
  const mine = ON.active && ON.myTurn();
  $('olClaim').style.display = (!gameOver && ON.active && !mine && ((!on && off >= 20) || idleSec >= 120)) ? '' : 'none';
  $('olResign').style.display = (!gameOver && ON.active) ? '' : 'none';
  $('olAgain').style.display = gameOver ? '' : 'none';
}
async function rematchCheck() {
  if (!gameOver || !G.am || !G.bm || !G.am.rm || !G.bm.rm) return;
  if (role === 'a' && !sent.mkNext) {
    sent.mkNext = 1;
    for (let i = 0; i < 5; i++) {
      const c = String(Math.floor(Math.random() * 9000) + 1000);
      try { await set(ref(db, 'mp/' + c + '/a'), me); await set(ref(db, 'mp/' + c + '/am/mode'), ON.mode); await W('am/next', c); break; } catch (e) {}
    }
  }
  if (!G.am || !G.am.next || ON.switching) return;
  {
    ON.switching = true; const c = G.am.next;
    try { if (role === 'b') await set(ref(db, 'mp/' + c + '/b'), me); } catch (e) { olMsg('再來一局失敗：' + (e.code || e.message)); return; }
    switchRoom(c);
  }
}
function switchRoom(c) {
  if (unsubRoom) unsubRoom();
  try { set(ref(db, 'mp/' + code + '/pres/' + role), false); } catch (e) {}
  for (const k of Object.keys(sent)) delete sent[k];
  waiters.length = 0; G = {}; code = c; seedHex = null; seedReady = false; started = false; nextIn = 1; sendN = 0; pumping = false; M = null; P = null;
  ON.active = false; ON.pending = false; offSince = null;
  setStatus('準備下一局…洗牌中');
  begin();
}

// ---------- 邀請連結：?room=1234&mode=normal ----------
(function () {
  const qp = new URLSearchParams(location.search), qr = qp.get('room'), qm = qp.get('mode');
  if (!/^\d{4}$/.test(qr || '') || !OKMODES.includes(qm)) return;
  const card = document.querySelector('.mode-card[data-mode="' + qm + '"]'); if (!card) return;
  card.click(); $('mOnline').click(); $('olCode').value = qr;
  const t = setInterval(() => { if (!$('olJoin').disabled) { clearInterval(t); $('olJoin').click(); } }, 200);
})();
