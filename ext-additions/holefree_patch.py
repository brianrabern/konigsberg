#!/usr/bin/env python3
"""Weaken one hypothesis of cvlessis/bkdb proofs/k6-free (commit a55194f) in a checked-out copy.

The proof assumes `G.CliqueFree 6` and uses it in exactly two places, both for a 6-clique inside `A + h` at an
optimal state `(h, A, R)` of the 8-critical set.  This script replaces the hypothesis by exactly that:

    HoleFree G := for every 8-critical U and optimal state (h, A, R) of U, no 6-clique lies inside A + h.

Nothing else in the proof changes.  Usage: holefree_patch.py <path to proofs/k6-free>.  Fails if the text it
expects is not there.  The proof itself is not ours and is not stored in this repository.
"""
import pathlib, sys

root = pathlib.Path(sys.argv[1])
OLD, NEW = "(hK : G.CliqueFree 6)", "(hK : HoleFree G)"
DEF = '''/-- (Added by holefree_patch.py.)  No optimal state of an 8-critical set has a 6-clique inside `A + h`. -/
def HoleFree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U → Optimal G U h A R →
    ∀ Q : Finset V, Q ⊆ insert h A → ¬ G.IsNClique 6 Q

'''
expected = {"BK9/Partition.lean": 12, "BK9/Witnesses.lean": 15, "BK9/Reference.lean": 11, "BK9.lean": 2}
for f, n in expected.items():
    p = root / f
    s = p.read_text()
    assert s.count(OLD) == n, (f, s.count(OLD))
    s = s.replace(OLD, NEW)
    if f == "BK9/Partition.lean":
        for a, b, k in [
            ("/-! ### The propagation step -/", DEF + "/-! ### The propagation step -/", 1),
            ("obtain ⟨Q, -, -, hQ, -⟩ := tight_clique (k := 5)", "obtain ⟨Q, hQJ, -, hQ, -⟩ := tight_clique (k := 5)", 1),
            ("obtain ⟨Q, -, hQ⟩ := hM (insert h A)", "obtain ⟨Q, hQJ, hQ⟩ := hM (insert h A)", 1),
            ("exact hK Q hQ", "exact hK U h A R hU ho Q hQJ hQ", 2),
        ]:
            assert s.count(a) == k, (a, s.count(a))
            s = s.replace(a, b)
    if f == "BK9.lean":
        i = s.index("/-- The same theorem with no decidability assumptions")
        j = s.rindex("end BK9.K6Free")
        s = s[:i] + s[j:]
    assert "CliqueFree" not in s or f == "BK9.lean", f
    p.write_text(s)
    print("patched", f, n)
