// 洗牌 + 翻牌保密（交換加密 / mental poker）。兩人各持一把「每格專屬」的鑰匙，
// 一格要同時拿到雙方的鑰匙才解得開，所以任何一方都無法提前偷看沒翻的棋。
(function (root) {
  const P = BigInt('0xDE53078749618B844F37F1FB1BBEE3438F54CF2F808500B495392EB2B00FECC4D80DDED1C22248AB148FD7808E426AD7B3AD03CA4AFCC3F901884CB7046761F8FF1A40368EC5E4254F4F6EE9102A37BE59AFFBF02EDAA134ACE718014DF89E56790CEEAEBEE0A4B4919A0232C5BC78DB3165EA0C6FB79E83B5C0DB4CB548F21F');
  const Q = (P - 1n) / 2n, HEXLEN = 256;
  const cr = (typeof crypto !== 'undefined' && crypto.getRandomValues) ? crypto : require('crypto').webcrypto;

  function modpow(b, e, m) { let r = 1n; b %= m; while (e > 0n) { if (e & 1n) r = r * b % m; e >>= 1n; b = b * b % m; } return r; }
  function gcd(a, b) { while (b) { [a, b] = [b, a % b]; } return a; }
  function inv(a, m) { let [r0, r1, s0, s1] = [m, a % m, 0n, 1n]; while (r1) { const q = r0 / r1; [r0, r1] = [r1, r0 - q * r1]; [s0, s1] = [s1, s0 - q * s1]; } return ((s0 % m) + m) % m; }
  function rndBelow(n) {
    const bytes = Math.ceil(n.toString(16).length / 2) + 8, a = new Uint8Array(bytes); cr.getRandomValues(a);
    let x = 0n; for (const v of a) x = (x << 8n) | BigInt(v); return x % n;
  }
  function genKey() { for (;;) { let k = rndBelow(P - 4n) + 3n; if (!(k & 1n)) k += 1n; if (k < P - 1n && k % Q !== 0n && gcd(k, P - 1n) === 1n) return k; } }
  function make(N) {
  const enc = (x, k) => modpow(x, k, P);
  const dec = (x, k) => modpow(x, inv(k, P - 1n), P);
  const plain = i => BigInt(i + 2) ** 2n % P;           // 平方：全部落在同一類，不洩漏奇偶
  function decode(x) { for (let i = 0; i < N; i++) if (plain(i) === x) return i; return -1; }
  function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = Number(rndBelow(BigInt(i + 1))); [a[i], a[j]] = [a[j], a[i]]; } return a; }
  const toHex = b => b.toString(16).padStart(HEXLEN, '0');
  function fromHex(s) {
    if (typeof s !== 'string' || s.length > HEXLEN || !/^[0-9a-f]+$/.test(s)) throw new Error('格式錯誤');
    const v = BigInt('0x' + s); if (v < 2n || v >= P) throw new Error('範圍錯誤'); return v;
  }
  const packList = l => l.map(toHex).join(',');
  function unpackList(s) {
    if (typeof s !== 'string') throw new Error('格式錯誤');
    const p = s.split(','); if (p.length !== N) throw new Error('長度錯誤'); return p.map(fromHex);
  }

  class Player {
    constructor(role) { this.role = role; this.key = null; this.cellKeys = null; this.C = null; }
    // A: 步驟1  B: 步驟2  A: 步驟3  B: 步驟4
    step1() { this.key = genKey(); const L = []; for (let i = 0; i < N; i++) L.push(enc(plain(i), this.key)); return packList(shuffle(L)); }
    step2(L1) { this.key = genKey(); return packList(shuffle(unpackList(L1).map(x => enc(x, this.key)))); }
    step3(L2) { this.cellKeys = Array.from({length: N}, genKey); return packList(unpackList(L2).map((x, j) => enc(dec(x, this.key), this.cellKeys[j]))); }
    step4(L3) { this.cellKeys = Array.from({length: N}, genKey); return packList(unpackList(L3).map((x, j) => enc(dec(x, this.key), this.cellKeys[j]))); }
    setBoard(L) { this.C = unpackList(L); }
    myKey(j) { return toHex(this.cellKeys[j]); }
  }
  // 兩把鑰匙都有時，解出第 j 格的身分（0..31），失敗回 -1
  function open(C, j, kaHex, kbHex) {
    try { return decode(dec(dec(C[j], fromHex(kaHex)), fromHex(kbHex))); } catch (e) { return -1; }
  }
  // 結束後稽核：全部鑰匙公開，必須剛好是 32 個不重複的合法身分
  function audit(C, KA, KB) {
    const seen = new Set();
    for (let j = 0; j < N; j++) { const id = open(C, j, KA[j], KB[j]); if (id < 0 || seen.has(id)) return false; seen.add(id); }
    return seen.size === N;
  }
    return {Player, open, audit, N};
  }
  const api = make(32); api.make = make;
  if (typeof module !== 'undefined') module.exports = api; else root.MP = api;
})(this);
