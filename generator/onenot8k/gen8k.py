#!/usr/bin/env python3
"""Rows "At fan-in two, one NOT gate saves nothing on edges ..." on eight vertices, dense graphs.

The proof text is that of the merged L_meta_28304 (same repository, Apache-2.0; its header names its own sources:
the search engine of L_meta_1673 and the NOT-aware root of L-meta-15028).  Its search runs inside Lean.  Only the
data of the graph changes; this program computes that data:

  rows       64 true inputs outside the pairs; then the pairs (x true, y false) grouped by x; then grouped by y
  pairs      (edge, maximal independent set), (edge, empty set), every (x true, x minus one vertex false)
  tables     AND/OR circuit sizes of the graph with one, two or three vertices deleted (lower bounds the file proves)
  witness    an AND/OR circuit of the least size found; the root bound is that size minus one

  python3 gen8k.py <step id> <statement file> <out.lean> [seconds per search]
Exit 0: file written (it still has to compile: the bounds are checked by Lean).  Exit 3: not such a row."""
import itertools, json, os, random, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'encoder'))
import msynth
TEMPLATE_ID = 'L_meta_28304'

TEMPLATE15_ID = 'L_meta_60285'     # 15-gate graphs: the same engine with a second table (bounds for circuits with one NOT)

def template(tid=None):
    return subprocess.run(['git', '-C', '/home/user/pequalnp-proofs', 'show', f'upstream/main:lean/PEqualNP/Outside/{tid or TEMPLATE_ID}.lean'],
                          capture_output=True, text=True, check=True).stdout

def parse(stmt):
    if stmt.startswith('¬'): return None
    m = re.search(r'∀ x : Fin 8 → Bool, PEqualNP\.CircuitLowerBounds\.Circuit\.eval ⟨gates, o⟩ \(List\.ofFn x\) = decide \(∃ i < \(\[([0-9, ]+)\] : List ℕ\)\.length / 2', stmt)
    if not m or 'gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not' not in stmt: return None
    v = [int(x) for x in m.group(1).split(',')]
    return [(v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)], m.group(1)

def fval(E, x): return any(x >> a & 1 and x >> b & 1 for a, b in E)

def mono(E, vs, lo, hi, secs, shaped=False):
    """Least k in lo..hi with an AND/OR circuit for the edge function on vs found within the time; (k, gates, out).
    A circuit of AND and OR gates is monotone, so it is right everywhere once it is right on the edges (the least
    true inputs) and on the maximal independent sets (the greatest false inputs): only those rows are given."""
    vs = sorted(vs); n = len(vs); idx = {v: i for i, v in enumerate(vs)}
    ed = [(idx[a], idx[b]) for a, b in E if a in idx and b in idx]
    if not ed: return 0, [], None
    f = lambda r: any(r >> a & 1 and r >> b & 1 for a, b in ed)
    rows = sorted(set((1 << a) | (1 << b) for a, b in ed)) + [r for r in range(1 << n) if not f(r) and all(f(r | 1 << v) for v in range(n) if not r >> v & 1)]
    R = len(rows); incols = [sum(1 << j for j, r in enumerate(rows) if r >> i & 1) for i in range(n)]
    target = sum(1 << j for j, r in enumerate(rows) if f(r))
    for k in range(max(1, lo), hi + 1):
        res = None
        if shaped:
            # the usual shape of a least circuit: p ORs of inputs, then q ANDs of those, then q - 1 ORs joining them
            for q in range(1, k // 2 + 2):
                pp = k - 2 * q + 1
                if pp < 0: break
                def extra(L, pp=pp, q=q):
                    cl = []; op, sa, sb = L['op'], L['sa'], L['sb']
                    for g in range(k):
                        isand = pp <= g < pp + q
                        cl.append([op[g]] if isand else [-op[g]])
                        for j in range(n + g):
                            if isand and j >= n + pp: cl += [[-sa[g][j]], [-sb[g][j]]]
                            if g >= pp + q and j < n + pp: cl += [[-sa[g][j]], [-sb[g][j]]]
                    return cl
                res = msynth.search(n, incols, R, [target], k, 'andor', secs, 0, extra)
                if isinstance(res, tuple): break
        else:
            res = msynth.search(n, incols, R, [target], k, 'andor', secs, 0)
        if isinstance(res, tuple):
            gates, outw = res[0], res[1][0]
            def ev(r):
                w = [bool(r >> i & 1) for i in range(n)]
                for op, a, b in gates: w.append((w[a] and w[b]) if op == 'and' else (w[a] or w[b]))
                return w[outw]
            assert all(ev(r) == f(r) for r in range(1 << n))
            return k, gates, outw
    return None, None, None

def combos5(k):
    """Gate patterns OR^p1 AND^q1 OR^p2 AND^q2 OR^r of k gates: five layers.  The least circuits of the densest graphs
    have this form (an AND feeds ORs that feed further ANDs); the three-layer shape misses them by one gate."""
    out = []
    for q1 in (1, 2):
        for q2 in (2, 3):
            for r in (q2 - 1, q2):
                for p2 in (3, 2):
                    p1 = k - q1 - q2 - r - p2
                    if p1 >= 3 and r >= 1: out.append((p1, q1, p2, q2, r))
    out.sort(key=lambda c: (c not in ((8, 1, 3, 2, 1), (6, 2, 3, 2, 2)), ))
    return out

def _one5(a):
    E, vs, combo, secs = a
    vs = sorted(vs); n = len(vs); idx = {v: i for i, v in enumerate(vs)}
    ed = [(idx[x], idx[y]) for x, y in E if x in idx and y in idx]
    f = lambda r: any(r >> x & 1 and r >> y & 1 for x, y in ed)
    rows = sorted(set((1 << x) | (1 << y) for x, y in ed)) + [r for r in range(1 << n) if not f(r) and all(f(r | 1 << v) for v in range(n) if not r >> v & 1)]
    R = len(rows); incols = [sum(1 << j for j, r in enumerate(rows) if r >> i & 1) for i in range(n)]
    target = sum(1 << j for j, r in enumerate(rows) if f(r)); k = sum(combo); lay = []
    for i, c in enumerate(combo): lay += [i] * c
    def extra(L):
        # the wiring of the five-layer circuits in merged files: the last gate is the output, an AND never reads
        # an AND, the last ORs join ANDs (or one another), and a middle OR reads an AND of the second layer or
        # another middle OR.  With these rules the solver finds the known circuits several times faster.
        op, sa, sb, ts = L['op'], L['sa'], L['sb'], L['ts']
        cl = [[op[g]] if lay[g] % 2 == 1 else [-op[g]] for g in range(k)]
        cl.append([ts[0][k - 1]])
        for g in range(k):
            lg = lay[g]
            for j in range(n + g):
                lj = -1 if j < n else lay[j - n]
                if (lg in (1, 3) and lj in (1, 3)) or (lg == 4 and lj in (-1, 0, 2)): cl += [[-sa[g][j]], [-sb[g][j]]]
            if lg == 2:
                lo = [j for j in range(n, n + g) if lay[j - n] in (1, 2)]
                cl.append([sa[g][j] for j in lo] + [sb[g][j] for j in lo])
        return cl
    res = msynth.search(n, incols, R, [target], k, 'andor', secs, 0, extra)
    if not isinstance(res, tuple): return None
    gates, outw = res[0], res[1][0]
    def ev(r):
        w = [bool(r >> i & 1) for i in range(n)]
        for op, x, y in gates: w.append((w[x] and w[y]) if op == 'and' else (w[x] or w[y]))
        return w[outw]
    assert all(ev(r) == f(r) for r in range(1 << n))
    return k, gates, outw

def mono5(E, vs, k, secs=30.0, procs=3):
    """A circuit of exactly k gates in one of the five-layer patterns, searched side by side; (k, gates, out) or Nones."""
    import multiprocessing
    with multiprocessing.Pool(procs) as pool:
        # the two patterns seen in merged files come first and get three times the time
        for res in pool.imap_unordered(_one5, [(E, vs, c, secs * (8 if i < 2 else 1)) for i, c in enumerate(combos5(k))]):
            if res: pool.terminate(); return res
    return None, None, None

SO = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
HELP = """lemma okT_nil {E Q : List (ℕ × ℕ)} {Z L : ℕ} : okT E Q Z L [] = true := by
  unfold okT
  simp only [List.all_nil]
lemma okT_cons {E Q : List (ℕ × ℕ)} {Z L t : ℕ} {ts : List ℕ} (h : chk E Q Z (L - 1) t FF 1 = false)
    (hs : okT E Q Z L ts = true) : okT E Q Z L (t :: ts) = true := by
  unfold okT at hs ⊢
  simp only [List.all_cons, h, hs, Bool.not_false, Bool.and_self]
lemma okE_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} {ts : List ℕ} (hr : List.range L = ts)
    (hp : (pOk Z Q && Nat.ble L 15) = true) (hT : okT E Q Z L ts = true) : okE E Q (Z, L) = true := by
  subst hr
  unfold okE
  simp only [hT, Bool.or_true, Bool.and_true]
  exact hp
"""

def split_tables(t, per_t_from=13):
    """The checks of the tables "minus two vertices" and "minus one vertex" as one theorem per entry, and an entry
    with a bound of per_t_from gates or more as one theorem per value of t.  The statements r2 and r1 stay as they
    were; only the size of each piece the kernel evaluates changes (a piece's memory is given back when it ends:
    as one piece, the table of a 15-gate graph needed more memory than the machine these files are compiled on)."""
    anchor = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem r3 : '
    assert anchor in t
    t = t.replace(anchor, HELP + anchor, 1)
    for name, tab, Q in (('r2', 'rt2', 'pr rt3'), ('r1', 'rt1', 'pr (rt2 ++ rt3)')):
        ent = [(int(a), int(b)) for a, b in re.findall(r'\((\d+), (\d+)\)', re.search(r'^def %s : List \(ℕ × ℕ\) := \[(.*)\]$' % tab, t, re.M).group(1))]
        old = SO + f'theorem {name} : {tab}.all (fun e => okE [] ({Q} e.1) e) = true := by decide +kernel\n'
        assert old in t, name
        new = ''
        for i, (a, b) in enumerate(ent):
            if b >= per_t_from:
                new += SO + f'theorem {name}_{i}_pre : (pOk {a} ({Q} {a}) && Nat.ble {b} 15) = true := by decide +kernel\n'
                for q in range(b):
                    new += SO + f'theorem {name}_{i}_{q} : chk [] ({Q} {a}) {a} ({b} - 1) {q} FF 1 = false := by decide +kernel\n'
                chain = 'okT_nil'
                for q in reversed(range(b)): chain = f'(okT_cons {name}_{i}_{q} {chain})'
                new += f'theorem {name}_{i} : okE [] ({Q} {a}) ({a}, {b}) = true :=\n  okE_of (ts := {list(range(b))}) (by decide) {name}_{i}_pre {chain}\n'
            else:
                new += SO + f'theorem {name}_{i} : okE [] ({Q} {a}) ({a}, {b}) = true := by decide +kernel\n'
        new += f'theorem {name} : {tab}.all (fun e => okE [] ({Q} e.1) e) = true := by\n'
        new += f'  simp only [{tab}, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]\n'
        new += '  exact ⟨' + ', '.join(f'{name}_{i}' for i in range(len(ent))) + '⟩\n'
        t = t.replace(old, new, 1)
    return t

def big(v):
    words = []
    while True:
        words.append(v & (2 ** 64 - 1)); v >>= 64
        if v == 0: break
    words.reverse(); e = hex(words[0])
    for w in words[1:]: e = f'Nat.lor (Nat.shiftLeft ({e}) 64) {hex(w)}'
    return e

def render15(step, stmt, flat, E, m, gates, outw, ents, NN, vals, segsX, segsY):
    """The file for a graph of m gates (m at most 15) on the text of the merged L_meta_60285: the tables of AND/OR
    sizes as before, the same entries again as bounds for circuits with one NOT gate (each checked by Lean), and the
    root check for one NOT cut into pieces by the buckets of the first pair (GEN8K_ROOT pieces, 12 unless set)."""
    L = m - 1
    t = template(TEMPLATE15_ID)
    def sub_line(prefix, new, count=1):
        nonlocal t
        lines = t.split('\n'); n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == count, (prefix, n)
        t = '\n'.join(lines)
    for k, v in enumerate(vals): sub_line(f'def bigNat_{k} : Nat := ', f'def bigNat_{k} : Nat := {big(v)}')
    sub_line('def NN : Nat := ', f'def NN : Nat := {NN}')
    fmt = lambda S: '[' + ', '.join(f'({a}, {b})' for a, b in S) + ']'
    sub_line('def segsX : List (ℕ × ℕ) := ', 'def segsX : List (ℕ × ℕ) := ' + fmt(segsX))
    sub_line('def segsY : List (ℕ × ℕ) := ', 'def segsY : List (ℕ × ℕ) := ' + fmt(segsY))
    i0 = t.index('def rt3_0 : List (ℕ × ℕ) := ')
    i1 = t.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit')
    def chunks(S, n): return [S[i:i + n] for i in range(0, len(S), n)] or [[]]
    def nest(parts, f):
        e = parts[0]
        for x in parts[1:]: e = f'{f}({e}) ({x})' if f.endswith(' ') else f'({f} {e} {x})'
        return e
    def cat(names):
        e = names[0]
        for x in names[1:]: e = f'({e} ++ {x})'
        return e
    blk = ''; names = {}
    per = {'rt3': 9, 'rt2': 5, 'rt1': 1, 'bq3': 9, 'bq2': 4, 'bq1': 1}
    for pre in ('rt', 'bq'):
        for d in (3, 2, 1):
            cs = chunks(ents[d], per[f'{pre}{d}']); names[f'{pre}{d}'] = [f'{pre}{d}_{i}' for i in range(len(cs))]
            for i, c in enumerate(cs): blk += f'def {pre}{d}_{i} : List (ℕ × ℕ) := {fmt(c)}\n'
            blk += f'def {pre}{d} : List (ℕ × ℕ) := {cat(names[f"{pre}{d}"])}\n'
        if pre == 'rt': blk += 'def rt : List (ℕ × ℕ) := rt1 ++ rt2 ++ rt3\n'
    blk += 'def rt_b : List (ℕ × ℕ) := up (bq1 ++ bq2 ++ bq3) rt\n'
    def ap(parts, f):
        e = parts[0]
        for x in parts[1:]: e = f'({f} {e} {x})'
        return e
    for d, Q, T, prev in ((3, 'pr [] e.1', '[]', '(by simp)'), (2, 'pr rt3 e.1', 'rt3', 'i3'), (1, 'pr (rt2 ++ rt3) e.1', 'rt2 ++ rt3', 'i23')):
        for i, nm in enumerate(names[f'rt{d}']):
            blk += SO + f'theorem r{d}_{i} : {nm}.all (fun e => okE [] ({Q}) e) = true := by decide +kernel\n'
        blk += f'lemma i{d} : ∀ e ∈ rt{d}, Imp [] e.1 e.2 := ' + ap([f'(okAll (T := {T}) r{d}_{i} {prev})' for i in range(len(names[f'rt{d}']))], 'apI') + '\n'
        if d == 2: blk += 'lemma i23 : ∀ e ∈ rt2 ++ rt3, Imp [] e.1 e.2 := apI i2 i3\n'
    blk += 'lemma ir : ∀ e ∈ rt, Imp [] e.1 e.2 := apI (apI i1 i2) i3\n'
    blk += SO + 'theorem root_p : pOk 0 rt = true := by decide +kernel\n'
    for q in range(4): blk += SO + f'theorem cr{q} : chk [] rt 0 {L - 1} {q} FF 1 = false := by decide +kernel\n'
    hi = list(range(4, L))
    blk += SO + f'theorem root_hi : okT [] rt 0 {L} {hi} = true := by decide +kernel\n'
    blk += f'lemma iroot : Imp [] 0 {L} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  have h := root_hi\n'
    blk += "  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at h\n"
    blk += '  obtain ⟨' + ', '.join(f'h{q}' for q in hi) + '⟩ := h\n  interval_cases t\n'
    blk += '\n'.join([f'  · exact (one1 cr{q})' for q in range(4)] + [f'  · exact one h{q}' for q in hi]) + ')\n'
    for d, a, prevb, ia, it in ((3, 'okB [] rt3 []', '(by simp)', 'i3', '(by simp)'), (2, 'okB bq3 rt2 rt3', 'ib3', 'i2', 'i3'),
                                (1, 'okB (bq2 ++ bq3) rt1 (rt2 ++ rt3)', 'ib23', 'i1', 'i23')):
        for i, nm in enumerate(names[f'bq{d}']):
            blk += SO + f'theorem b{d}_{i} : {nm}.all ({a}) = true := by decide +kernel\n'
        blk += f'lemma ib{d} : ∀ e ∈ bq{d}, ImpB [] e.1 (e.2 + 1) 1 := ' + ap([f'(okAllB b{d}_{i} {prevb} {ia} {it})' for i in range(len(names[f'bq{d}']))], 'apB') + '\n'
        if d == 2: blk += 'lemma ib23 : ∀ e ∈ bq2 ++ bq3, ImpB [] e.1 (e.2 + 1) 1 := apB ib2 ib3\n'
    blk += 'lemma ib_all : ∀ e ∈ bq1 ++ bq2 ++ bq3, ImpB [] e.1 (e.2 + 1) 1 := apB (apB ib1 ib2) ib3\n'
    blk += 'lemma ir_b : ∀ e ∈ rt_b, ImpB [] e.1 e.2 1 := up_imp ib_all ir\n'
    blk += SO + 'theorem root_pb : pOk 0 rt_b = true := by decide +kernel\n'
    MM = int(re.search(r'^def MM : ℕ := (\d+)$', t, re.M).group(1))
    G = int(os.environ.get('GEN8K_ROOT', '12'))
    masks = [(sum(1 << b for b in range(MM) if b % G == g), 1 if g == 0 else 0) for g in range(G)]
    for g, (hmask, ph) in enumerate(masks):
        blk += f'def hmb0_{g} : Nat := {big(hmask)}\n'
        blk += SO + f'theorem cb0_{g} : chk [] rt_b 0 {L} 1 hmb0_{g} {ph} = false := by decide +kernel\n'
    ml = '[' + ', '.join(f'(hmb0_{g}, {ph})' for g, (_, ph) in enumerate(masks)) + ']'
    blk += SO + f'theorem cfb0 : mFull {ml} = true := by decide +kernel\n'
    blk += f'lemma cxb0 : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt_b 0 {L} 1 p.1 p.2 = false := by\n'
    blk += f'  refine ⟨{ml}, cfb0, fun p hp => ?_⟩\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp\n'
    if G > 1: blk += '  rcases hp with ' + ' | '.join(['h'] * G) + '\n'
    else: blk += '  have h := hp\n'
    blk += ''.join(f'  · subst h; exact cb0_{g}\n' for g in range(G))
    blk += 'lemma iroot_one {S : Finset ℕ}\n'
    blk += f'    (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0)) (hl : Live Z0 (mz 0) (tz 0) {L} 1 S) : False :=\n'
    blk += f'  imp_of_live (L := {L + 1}) (Or.inl rfl) root_pb (by norm_num) ir_b (by omega) hS hl (fun q hq => iroot q hq) (Or.inr cxb0)\n'
    t = t[:i0] + blk + t[i1:]
    fx = ' || '.join(f'(x {a} && x {b})' for a, b in E)
    fb = ' || '.join(f'(x{a} && x{b})' for a, b in E)
    ef = None
    for a, b in E:
        term = f'(rawP.getD {a} 0 &&& rawP.getD {b} 0)'; ef = term if ef is None else f'({ef} ||| {term})'
    sub_line('def f (x : Fin 8 → Bool) : Bool := ', f'def f (x : Fin 8 → Bool) : Bool := {fx}')
    sub_line('def EF : ℕ := ', f'def EF : ℕ := {ef}')
    gl = ', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in gates)
    sub_line('def monotoneWitness : List Gate := ', f'def monotoneWitness : List Gate := [{gl}]')
    sub_line('  rcases hg with rfl | ', '  rcases hg with ' + ' | '.join(['rfl'] * m) + ' <;> simp')
    ttF = sum(1 << x for x in range(256) if fval(E, x))
    sub_line('def ttF : ℕ := ', f'def ttF : ℕ := {big(ttF)}')
    sub_line('    ttF.testBit (ttE x0 x1 x2 x3 x4 x5 x6 x7) = (', f'    ttF.testBit (ttE x0 x1 x2 x3 x4 x5 x6 x7) = ({fb}) := by')
    sub_line('theorem onWitEx : (ex ttM monotoneWitness ttV).getD ', f'theorem onWitEx : (ex ttM monotoneWitness ttV).getD {outw} 0 = ttF := by')
    sub_line('    Circuit.eval ⟨monotoneWitness, ', f'    Circuit.eval ⟨monotoneWitness, {outw}⟩ (List.ofFn x) = f x := by')
    sub_line('    (ttV.map fun v => v.testBit (ttE (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)))).getD ',
             f'    (ttV.map fun v => v.testBit (ttE (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)))).getD {outw} false) = f x')
    old_flat = re.search(r'theorem postedGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide \(∃ i < \(\[([0-9, ]+)\] : List ℕ\)', t).group(1)
    lines = t.split('\n')
    for i, l in enumerate(lines):
        if l.startswith('theorem postedGraphCorrect : '): lines[i] = l.replace('[' + old_flat + ']', '[' + flat + ']')
    t = '\n'.join(lines)
    sub_line('  · have hge : ', f'  · have hge : {m} ≤ gates.length := by')
    sub_line('      by_cases hlt2 : gates.length < ', f'      by_cases hlt2 : gates.length < {L}')
    sub_line('      · have heq : gates.length = ', f'      · have heq : gates.length = {L} := by omega')
    sub_line('    have hw : monotoneWitness.length = ', f'    have hw : monotoneWitness.length = {m} := rfl')
    sub_line('    exact ⟨monotoneWitness, ', f'    exact ⟨monotoneWitness, {outw}, monotoneWitnessBasis, by omega, fun x => (monotoneWitnessCorrect x).trans (postedGraphCorrect x)⟩')
    i0 = t.index('theorem onFinal : ') + len('theorem onFinal : '); i1 = t.index(' := by\n  intro gates o hfit hone hev', i0)
    t = t[:i0] + stmt + t[i1:]
    i0 = t.index(f'theorem PEqualNP.Outside.{TEMPLATE15_ID} : ') + len(f'theorem PEqualNP.Outside.{TEMPLATE15_ID} : '); i1 = t.index(f' :=\n  PEqualNP.Outside.{TEMPLATE15_ID}.onFinal', i0)
    t = t[:i0] + stmt + t[i1:]
    t = t.replace(TEMPLATE15_ID, step.replace('-', '_'))
    hdr = ('import PEqualNP.Defs\n\n-- The whole proof text is that of the merged ' + TEMPLATE15_ID + ' (easonyu42; same repository, Apache-2.0).\n'
           '-- Only the data of this graph was computed anew: the rows, the tables of sub-bounds, the witness, and the way\n'
           '-- the tables and the root check are cut into pieces.\n')
    t = t.replace('import PEqualNP.Defs\n', hdr, 1)
    return t

def build(step, stmt, secs=20.0, seed=1, log=print):
    p = parse(stmt)
    if not p: return None
    E, flat = p; V = list(range(8)); pc = lambda s: bin(s).count('1')
    heavy = bool(os.environ.get('GEN8K_HEAVY'))      # the quick look found no three-layer circuit of 14 gates
    top = int(os.environ.get('GEN8K_TOP', '15'))     # 16: also graphs of 16 gates (the text allows a root bound of 16)
    pre = (None, None, None)
    if heavy:
        # the 15-gate circuit first: without one the row is left at once (the tables take minutes to compute)
        pre = mono5(E, V, 15, 30.0)       # the two known patterns get four minutes each, the others 30 seconds
        if pre[0] is None: pre = mono(E, V, 15, 15, 10, shaped=True)
        if pre[0] is None and top < 16: log('no circuit of 15 gates found in the first look'); return None
    true_pts = [s for s in range(256) if fval(E, s)]; indep = [s for s in range(256) if not fval(E, s)]
    mis = [s for s in indep if all(fval(E, s | 1 << v) for v in V if not s >> v & 1)]
    edges = sorted((1 << a) | (1 << b) for a, b in E)
    pairs = set((x, y) for x in edges for y in mis) | set((x, 0) for x in edges)
    pairs |= set((x, x ^ (1 << v)) for x in true_pts for v in V if x >> v & 1 and not fval(E, x ^ (1 << v)))
    xs = sorted(set(x for x, _ in pairs)); ys = sorted(set(y for _, y in pairs))
    free = [s for s in true_pts if s not in set(xs)]
    if len(free) < 64: log('fewer than 64 spare true inputs'); return None
    rnd = random.Random(seed); fp = rnd.sample(free, 64)
    rows = [(x, 0, 'f') for x in fp]; segsX = []; segsY = []
    for x in xs:
        s = len(rows) - 1 if not segsX else segsX[-1][1]
        for y in ys:
            if (x, y) in pairs: rows.append((x, y, 'p'))
        rows.append((0, 0, 'h')); segsX.append((s, len(rows) - 1))
    for y in ys:
        s = segsX[-1][1] if not segsY else segsY[-1][1]
        for x in xs:
            if (x, y) in pairs: rows.append((x, y, 'p'))
        rows.append((0, 0, 'h')); segsY.append((s, len(rows) - 1))
    NN = len(rows)
    AA = sum(1 << i for i, r in enumerate(rows) if r[2] == 'p')
    HX = sum(1 << e for _, e in segsX); HY = sum(1 << e for _, e in segsY)
    raw = [sum(((r[0] >> v & 1) << i) | ((r[1] >> v & 1) << (NN + i)) for i, r in enumerate(rows)) for v in V]
    TG = sum(1 << i for i, r in enumerate(rows) if r[2] != 'h' and fval(E, r[0]))
    # tables: AND/OR sizes of the graph minus one, two, three vertices
    size = {}
    def c(Z, lo):
        k, _, _ = mono(E, [v for v in V if v not in Z], lo, 15, secs if len(Z) < 3 else 60, shaped=len(Z) < 3)
        return k
    t0 = time.time()
    for Z in itertools.combinations(V, 3): size[Z] = c(Z, 1)
    def deg(v, Z): return sum(1 for a, b in E if (a == v and b not in Z) or (b == v and a not in Z))
    def lower(Z):
        # deleting a vertex that still has an edge removes at least one gate of an AND/OR circuit
        return max(size[tuple(sorted(Z + (v,)))] + (1 if deg(v, Z) else 0) for v in V if v not in Z)
    # A table entry is a lower bound that Lean checks, and the check of an entry of 13 or more for a seven-vertex
    # part costs more memory than this machine has.  The merged 15-gate files claim at most 12 there, which is
    # enough for the root search; the same cap is used here (a part is searched only up to 11 gates: when no
    # circuit that small is found, 12 is claimed).
    CAP1 = 12
    for d in (2, 1):
        for Z in itertools.combinations(V, d):
            lo = lower(Z)
            if d == 1 and lo >= CAP1: size[Z] = CAP1; continue
            k, _, _ = mono(E, [v for v in V if v not in Z], lo, CAP1 - 1 if d == 1 else 15, secs, shaped=True)
            if k is None and d == 1: k = CAP1
            size[Z] = k
            if size[Z] is None: log('no circuit found for the graph minus', Z); return None
            if d == 1 and size[Z] > lo:
                # the three-layer shape can be a gate above the least circuit on the densest graphs: the five-layer
                # patterns are tried one gate below it (a bound that is too high would make the file fail)
                k = size[Z] - 1
                if k >= 8 and mono5(E, [v for v in V if v not in Z], k, 8.0)[0]:
                    log('minus', Z, ': a five-layer circuit of', k, 'gates, below the three-layer', size[Z]); size[Z] = k
    m = None
    for k in range(max(lower(()), 14 if heavy else 1), top + 1):
        if k >= 14 and heavy:
            if k == 15 and pre[0]: m, gates, outw = pre; break
            # the five-layer patterns first (they find the circuits the shape misses), then the shape from 15 on
            m, gates, outw = mono5(E, V, k, 20.0)
            if m is None and k >= 15: m, gates, outw = mono(E, V, k, k, 10, shaped=True)
        else:
            m, gates, outw = mono(E, V, k, k, 10 if k >= 13 else secs, shaped=True)
            if m is None and k >= 12: m, gates, outw = mono5(E, V, k, 20.0)
        if m: break
    if m is None: log('no circuit of at most 15 gates found for the whole graph'); return None
    log(f'sizes: whole graph {m}; minus one vertex {[size[(v,)] for v in V]}; searches took {time.time() - t0:.0f} s; rows {NN}')
    L = m - 1
    def tab(d):
        # (GEN8K_TABMAX: entries above this size are left out of the tables.  Each entry is a bound the file proves by a
        # search of its own, and for a graph of 13 gates the largest ones cost more memory than the root they would
        # shorten: with them the file of L-meta-117667 went past 12 GB, without them it compiled in 135 seconds and
        # 6 GB, the root cut into slices.)
        tabmax = int(os.environ.get('GEN8K_TABMAX', '10' if m >= 13 else '99'))
        ent = [(sum(1 << v for v in Z), size[Z]) for Z in itertools.combinations(V, d) if 1 <= size[Z] <= tabmax]
        return '[' + ', '.join(f'({a}, {b})' for a, b in sorted(ent)) + ']'
    if m >= 15 or os.environ.get('GEN8K_T15'):
        if m > 16: log('more than 16 gates: beyond both templates'); return None
        ents = {d: sorted((sum(1 << v for v in Z), size[Z]) for Z in itertools.combinations(V, d) if size[Z] >= 1) for d in (1, 2, 3)}
        t = render15(step, stmt, flat, E, m, gates, outw, ents, NN, [AA, HX, HY] + raw + [TG], segsX, segsY)
        return t, dict(m=m, L=L, NN=NN, sizes={''.join(map(str, Z)): s for Z, s in size.items()})
    t = template()
    def sub_line(prefix, new, count=1):
        nonlocal t
        lines = t.split('\n'); n = 0
        for i, l in enumerate(lines):
            if l.startswith(prefix): lines[i] = new; n += 1
        assert n == count, (prefix, n)
        t = '\n'.join(lines)
    vals = [AA, HX, HY] + raw + [TG]
    for k, v in enumerate(vals): sub_line(f'def bigNat_{k} : Nat := ', f'def bigNat_{k} : Nat := {big(v)}')
    sub_line('def NN : Nat := ', f'def NN : Nat := {NN}')
    fmt = lambda S: '[' + ', '.join(f'({a}, {b})' for a, b in S) + ']'
    sub_line('def segsX : List (ℕ × ℕ) := ', 'def segsX : List (ℕ × ℕ) := ' + fmt(segsX))
    sub_line('def segsY : List (ℕ × ℕ) := ', 'def segsY : List (ℕ × ℕ) := ' + fmt(segsY))
    for d in (1, 2, 3): sub_line(f'def rt{d} : List (ℕ × ℕ) := ', f'def rt{d} : List (ℕ × ℕ) := ' + tab(d))
    # the root block
    i0 = t.index('theorem root_0 : chk [] rt 0 '); i0 = t.rfind('set_option maxRecDepth', 0, t.rfind('set_option maxHeartbeats', 0, i0))
    i1 = t.index('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\nsection circuit')
    so = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
    if os.environ.get('GEN8K_SLICED', '1' if m >= 13 else '0') == '1' and 'def MM : ℕ := 214' in t:
        # Every root check cut into twelve by the residues modulo 214 that the search buckets its pairs by (the
        # cut of the merged V_meta_105762__k11, jascal, pull request 105956): one large evaluation by the kernel
        # becomes twelve small ones, and the memory the file needs falls with it.
        masks = [('0x1ffff', 1), ('0x7fffe0000', 0), ('0x1ffff800000000', 0), ('0x7fffe0000000000000', 0), ('0x1ffff800000000000000000', 0),
                 ('0x7fffe0000000000000000000000', 0), ('0xffff800000000000000000000000000', 0), ('0x3ffff0000000000000000000000000000000', 0),
                 ('0xffffc00000000000000000000000000000000000', 0), ('0x3ffff0000000000000000000000000000000000000000', 0),
                 ('0xffffc00000000000000000000000000000000000000000000', 0), ('0x3ffff0000000000000000000000000000000000000000000000000', 0)]
        assert sum(int(m, 16) for m, _ in masks) == 2 ** 214 - 1
        ml = '[' + ', '.join(f'({m}, {f})' for m, f in masks) + ']'
        blk = ''
        for q in range(L):
            for j, (mk, fl) in enumerate(masks): blk += so + f'theorem root_{q}_{j} : chk [] rt 0 {L - 1} {q} {mk} {fl} = false := by decide +kernel\n'
        blk += f'lemma iroot : Imp [] 0 {L} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n'
        for q in range(L):
            blk += f'  · refine ⟨{ml}, by decide +kernel, fun p hp => ?_⟩\n'
            blk += '    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
            blk += '    rcases hp with ' + ' | '.join(['rfl'] * len(masks)) + '\n'
            blk += ''.join(f'    · exact root_{q}_{j}\n' for j in range(len(masks)))
        blk = blk.rstrip('\n') + ')\n'
        for q in range(1, L + 1):
            for j, (mk, fl) in enumerate(masks): blk += so + f'theorem proot_{q}_{j} : chk [] rt 0 {L} {q} {mk} {fl} = false := by decide +kernel\n'
        blk += 'lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))\n'
        blk += f'    (hl : Live Z0 (mz 0) (tz 0) {L} t S) : False := by\n'
        blk += f'  have hmin : ∀ q < {L}, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq\n'
        blk += f'  have hm0 : Min Z0 (mz 0) (tz 0) {L} t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩\n'
        blk += f'  have htk : t < {L + 1} := by have := hm0.size.2; omega\n'
        blk += f'  have hM : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {L} t p.1 p.2 = false := by\n    interval_cases t\n'
        for q in range(1, L + 1):
            blk += f'    · refine ⟨{ml}, by decide +kernel, fun p hp => ?_⟩\n'
            blk += '      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp\n'
            blk += '      rcases hp with ' + ' | '.join(['rfl'] * len(masks)) + '\n'
            blk += ''.join(f'      · exact proot_{q}_{j}\n' for j in range(len(masks)))
        blk += f'  exact imp_of_live (L := {L + 1}) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin (Or.inr hM)\n'
    else:
        blk = ''
        for q in range(4): blk += so + f'theorem root_{q} : chk [] rt 0 {L - 1} {q} FF 1 = false := by decide +kernel\n'
        hi = list(range(4, L))
        blk += so + f'theorem root_hi : okT [] rt 0 {L} {hi} = true := by decide +kernel\n'
        blk += f'lemma iroot : Imp [] 0 {L} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  have h := root_hi\n'
        blk += '  simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true\'] at h\n'
        blk += '  obtain ⟨' + ', '.join(f'h{q}' for q in hi) + '⟩ := h\n  interval_cases t\n'
        cases = [f'  · exact one root_{q}' for q in range(4)] + [f'  · exact one h{q}' for q in hi]
        blk += '\n'.join(cases) + ')\n'
        for q in (1, 2, 3): blk += so + f'theorem proot_{q} : chk [] rt 0 {L} {q} FF 1 = false := by decide +kernel\n'
        hi2 = list(range(4, L + 1))
        blk += so + f'theorem proot_hi : okT [] rt 0 {L + 1} {hi2} = true := by decide +kernel\n'
        blk += 'lemma iroot_pos {t : ℕ} {S : Finset ℕ} (ht1 : 1 ≤ t) (hS : (S : Set ℕ) ⊆ C (mz 0) (WZ [] 0))\n'
        blk += f'    (hl : Live Z0 (mz 0) (tz 0) {L} t S) : False := by\n'
        blk += f'  have hmin : ∀ q < {L}, ¬ Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := fun q hq => iroot q hq\n'
        blk += f'  have hm0 : Min Z0 (mz 0) (tz 0) {L} t S := ⟨hl, fun q hq hs => hmin q hq (hs.mono le_rfl (by rintro x (hx | hx); exact hS hx; exact Or.inr hx))⟩\n'
        blk += f'  have htk : t < {L + 1} := by have := hm0.size.2; omega\n'
        blk += f'  have hM : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {L} t p.1 p.2 = false := by\n    have h := proot_hi\n'
        blk += '    simp only [okT, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true\'] at h\n'
        blk += '    obtain ⟨' + ', '.join(f'h{q}' for q in hi2) + '⟩ := h\n    interval_cases t\n'
        blk += '\n'.join([f'    · exact one proot_{q}' for q in (1, 2, 3)] + [f'    · exact one h{q}' for q in hi2]) + '\n'
        blk += f'  exact imp_of_live (L := {L + 1}) (Or.inl rfl) root_p (by norm_num) ir (by omega) hS hl hmin (Or.inr hM)\n'
    t = t[:i0] + blk + t[i1:]
    fx = ' || '.join(f'(x {a} && x {b})' for a, b in E)
    ef = None
    for a, b in E:
        term = f'(rawP.getD {a} 0 &&& rawP.getD {b} 0)'; ef = term if ef is None else f'({ef} ||| {term})'
    sub_line('def f (x : Fin 8 → Bool) : Bool := ', f'def f (x : Fin 8 → Bool) : Bool := {fx}')
    sub_line('def EF : ℕ := ', f'def EF : ℕ := {ef}')
    sub_line('theorem final : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 ', f'theorem final : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => {fx}) t → {L} ≤ t := by')
    sub_line("  have hlt' : t < ", f"  have hlt' : t < {L} := by omega")
    gl = ', '.join(f'⟨.{op}, [{a}, {b}]⟩' for op, a, b in gates)
    sub_line('def onWit : List Gate := ', f'def onWit : List Gate := [{gl}]')
    sub_line('  rcases hg with rfl | ', '  rcases hg with ' + ' | '.join(['rfl'] * m) + ' <;> simp')
    sub_line('    Circuit.eval ⟨onWit, ', f'    Circuit.eval ⟨onWit, {outw}⟩ (List.ofFn x) = f x := by')
    old_flat = re.search(r'theorem onGraphCorrect : ∀ x : Fin 8 → Bool, f x = decide \(∃ i < \(\[([0-9, ]+)\] : List ℕ\)', t).group(1)
    lines = t.split('\n')
    for i, l in enumerate(lines):
        if l.startswith('theorem onGraphCorrect : '): lines[i] = l.replace('[' + old_flat + ']', '[' + flat + ']')
    t = '\n'.join(lines)
    sub_line('  · have hge : ', f'  · have hge : {m} ≤ gates.length := by')
    sub_line('      by_cases hlt2 : gates.length < ', f'      by_cases hlt2 : gates.length < {L}')
    sub_line('      · have heq : gates.length = ', f'      · have heq : gates.length = {L} := by omega')
    sub_line('    have hw : onWit.length = ', f'    have hw : onWit.length = {m} := rfl')
    sub_line('    exact ⟨onWit, ', f'    exact ⟨onWit, {outw}, onWitBasis, by omega, fun x => (onWitCorrect x).trans (onGraphCorrect x)⟩')
    # the two statements: the posted one, verbatim
    i0 = t.index('theorem onFinal :\n') + len('theorem onFinal :\n'); i1 = t.index(' := by\n  intro gates o hfit _hone hev', i0)
    t = t[:i0] + stmt + t[i1:]
    i0 = t.index(f'theorem PEqualNP.Outside.{TEMPLATE_ID} :\n') + len(f'theorem PEqualNP.Outside.{TEMPLATE_ID} :\n'); i1 = t.index(f' :=\n  PEqualNP.Outside.{TEMPLATE_ID}.onFinal', i0)
    t = t[:i0] + stmt + t[i1:]
    t = t.replace(TEMPLATE_ID, step.replace('-', '_'))
    note = ''
    # off unless asked for: the pieces are smaller, but the largest single piece of a 15-gate graph still needs about
    # 13 GB, so the split alone does not make such a file compile on a 15 GB machine
    if os.environ.get('GEN8K_SPLIT') and (m >= 15 or max(size[(v,)] for v in V) >= 13):
        t = split_tables(t)
        note = '-- The two table checks r2 and r1 are evaluated entry by entry (three small lemmas put them together), to keep the memory of each step small.\n'
    t = t.replace('import PEqualNP.Defs\n', 'import PEqualNP.Defs\n\n-- The whole proof text is that of the merged ' + TEMPLATE_ID + ' (same repository, Apache-2.0), whose header follows;\n-- only the data of this graph (rows, tables of sub-bounds, bounds, witness) was computed anew.\n' + note, 1)
    return t, dict(m=m, L=L, NN=NN, sizes={''.join(map(str, Z)): s for Z, s in size.items()})

def probe(stmt, secs=12.0, top=14):
    """A quick look before a row is taken: the least number of gates up to `top` for which a circuit of the usual
    shape is found within the time, or None (then the graph very likely needs more, and its file is a heavy one)."""
    p = parse(stmt)
    if not p: return None
    E, _ = p
    k, _, _ = mono(E, list(range(8)), top, top, secs, shaped=True)
    return k

if __name__ == '__main__':
    if sys.argv[1] == '--probe':
        # (GEN8K_PROBE_TOP: the size looked for.  13 while the loops share the machine: larger graphs are handed back
        # there, so they are better not taken at all.)
        k = probe(open(sys.argv[2]).read().strip(), float(sys.argv[3]) if len(sys.argv) > 3 else 12.0, int(os.environ.get('GEN8K_PROBE_TOP', '13')))
        print('PROBE', k); sys.exit(0 if k else 4)
    step, sf, out = sys.argv[1:4]; secs = float(sys.argv[4]) if len(sys.argv) > 4 else 20.0
    r = build(step, open(sf).read().strip(), secs)
    if not r: print('not a row of this family, or no data'); sys.exit(3)
    open(out, 'w').write(r[0]); json.dump(r[1], open(out + '.json', 'w')); print('written', r[1]['m'], 'gates witness, root bound', r[1]['L'], 'rows', r[1]['NN']); sys.exit(0)
