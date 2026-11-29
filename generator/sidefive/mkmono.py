#!/usr/bin/env python3
"""The file for "no AND/OR circuit of fan-in two with at most s gates represents the 5 by 5 table T on the one-a-side
promise", by a solver certificate replayed with the project's checker:

  the formula   Link.enc2 (5 + 5) s (Promise.gMask 5 5 T) (Promise.repRows 5 5)   (PEqualNP.Library.LRAT)
  written as DIMACS by the project's notes/data/lrat-link/genmono.py with the function and the row list replaced
  by the promise ones (the same change generator/lratfloor/gennot_promise.py makes to gennot.py);
  cadical gives an LRAT refutation; the project's genrow.py packs it; the last line is Promise.rep_lower_mask.

  mkmono(step, T, s, out, secs) -> (0, info) written; (1, why) a circuit exists or the solver ran out of time."""
import os, re, subprocess, sys
S = '/tmp/claude-0/-home-user-pequalnp-proofs/740307a3-5578-556b-b545-0397351cd4f4/scratchpad'
REPO = '/home/user/pequalnp-proofs'

def show(path):
    return subprocess.run(['git', '-C', REPO, 'show', f'upstream/main:{path}'], capture_output=True, text=True, check=True).stdout

def tools():
    d = f'{S}/lrat'; os.makedirs(d, exist_ok=True)
    packer = f'{d}/genrow.py'
    if not os.path.exists(packer):
        src = show('notes/data/lrat-link/genrow.py'); assert 'K = 1024 // W' in src
        # join.txt: a numeral longer than 20 digits is refused, so the words are kept below 2^61
        open(packer, 'w').write(src.replace('K = 1024 // W', 'K = max(1, 60 // W)'))
    gen = f'{d}/genmono_promise.py'
    if not os.path.exists(gen):
        src = show('notes/data/lrat-link/genmono.py')
        a = src.index('n, s = int(sys.argv[1]), int(sys.argv[2])'); b = src.index('def ix(kd, j, a)')
        mid = ('n0, m0, MASK, s = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])\n'
               'out = sys.argv[5]\nn = n0 + m0\ndrop = {"lex"}\nR = 1 << n\nA = R + n + s + 1\n'
               'def log2(x): return x.bit_length() - 1 if x > 0 else 0\n'
               'def g(r): return (MASK >> (m0 * log2(r % (1 << n0)) + log2(r >> n0))) & 1 == 1\n'
               'ROWS = [(1 << u) + (1 << (n0 + v)) for u in range(n0) for v in range(m0)]\n')
        assert 'A = R + n + s + 1' in src[a:b]
        open(gen, 'w').write(src[:a] + mid + src[b:])
    return packer, gen

def mkmono(step, T, s, out, secs='120'):
    packer, gen = tools()
    work = f'{S}/lrat/work'; os.makedirs(work, exist_ok=True)
    tag = step.replace('-', '_'); ns = f'PEqualNP.Outside.{tag}_aux'
    cnf, lrat, raw = f'{work}/{tag}.cnf', f'{work}/{tag}.lrat', f'{work}/{tag}.raw.lean'
    subprocess.run([sys.executable, gen, '5', '5', str(T), str(s), cnf], capture_output=True, check=True)
    if os.path.exists(lrat): os.unlink(lrat)
    r = subprocess.run(['cadical', '-q', '-t', str(secs), '--unsat', '--seed=2', '--lrat', '--no-binary', cnf, lrat], capture_output=True, text=True)
    if r.returncode != 20: return 1, f'no refutation: cadical exit {r.returncode} (10 = a circuit exists, 0 = out of time)'
    g = subprocess.run([sys.executable, packer, cnf, lrat, raw, ns, '10', str(s), '0', 'true', '--enc2', '--seg', '60000'], capture_output=True, text=True)
    if g.returncode: return 1, 'packer failed: ' + g.stderr[-300:]
    txt = open(raw).read()
    i = txt.index('def c_Kw_0'); j = txt.index('/-- Every circuit')
    body = txt[i:j]
    body = re.sub(r'^(def c_\w+ : List Nat := \[)', r'set_option maxRecDepth 1000000 in\n\1', body, flags=re.M)
    body = re.sub(r'^(theorem )', r'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n\1', body, flags=re.M)
    info = g.stdout.strip().split('\n')[-1]
    head = f'''import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.PromiseGen

-- No AND/OR circuit of fan-in two with at most {s} gates represents the 5 by 5 table {T} on the one-a-side promise.
-- The formula handed to the checker is the library formula
--   enc2 (5 + 5) {s} (Promise.gMask 5 5 {T}) (Promise.repRows 5 5)
-- itself; the certificate is a CaDiCaL LRAT refutation, trimmed and packed by the project's
-- notes/data/lrat-link/genrow.py ({info}).

namespace {ns}
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.Link

def F : List (List ℕ) := enc2 (5 + 5) {s} (Promise.gMask 5 5 {T}) (Promise.repRows 5 5)

'''
    tail = f'''end {ns}

theorem {ns}.floor : ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 5) (v : Fin 5) => ({T} : ℕ).testBit (5 * u + v)) {s} :=
  PEqualNP.Library.LRAT.Promise.rep_lower_mask 5 5 {T} {s} {ns}.unsat
'''
    open(out, 'w').write(head + body + tail)
    return 0, info
