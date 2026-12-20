#!/usr/bin/env python3
"""Second patch, applied after holefree_patch.py to the same checked-out copy of proofs/k6-free.

The cost of that proof is 2e(A) + 2e(R) - 4|A|.  The term in |A| enters the proof only through two
identities for moves that keep |A| fixed.  This script replaces it by an arbitrary function of |A|,
supplied through a type class so that no call site changes:

    class Pen (V) where pen : Nat -> Int          cost G A R := e2 G A + e2 G R + Pen.pen |A|

Usage: pen_patch.py <path to proofs/k6-free>.  Fails if the text it expects is not there.
"""
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
VAR = "variable {V : Type*} [DecidableEq V]"
CLASS = '''/-- (Added by pen_patch.py.)  An arbitrary term of the cost that depends only on the size of `A`. -/
class Pen (V : Type*) where
  /-- the term, as a function of `|A|` -/
  pen : ℕ → ℤ

'''
expected = {"BK9/Partition.lean": 4, "BK9/Witnesses.lean": 5, "BK9/Reference.lean": 2, "BK9.lean": 2}
for f, n in expected.items():
    p = root / f
    s = p.read_text()
    assert "HoleFree" in s, f                      # holefree_patch.py has run
    assert s.count(VAR) == n, (f, s.count(VAR))
    if f == "BK9/Partition.lean":
        a = "namespace BK9.K6Free\n\n" + VAR
        assert s.count(a) == 4, s.count(a)
        s = s.replace(a, "namespace BK9.K6Free\n\n" + CLASS + VAR, 1)
        b = "(e2 G A : ℤ) + (e2 G R : ℤ) - 4 * (A.card : ℤ)"
        assert s.count(b) == 1
        s = s.replace(b, "(e2 G A : ℤ) + (e2 G R : ℤ) + Pen.pen (V := V) A.card")
    s = s.replace(VAR, VAR + " [Pen V]")
    lines = s.split("\n")
    k = 0
    while lines[k].startswith("import "):
        k += 1
    assert k >= 1, f
    lines.insert(k, "\nset_option linter.unusedSectionVars false")
    p.write_text("\n".join(lines))
    print("pen-patched", f, n)
