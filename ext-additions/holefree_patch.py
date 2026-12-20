#!/usr/bin/env python3
"""Weaken one hypothesis of cvlessis/bkdb proofs/k6-free (commit a55194f) in a checked-out copy.

The proof assumes `G.CliqueFree 6` and uses it in exactly three places (twice in Partition.lean, once in
Witnesses.lean), each time for a 6-clique that contains the hole of an optimal state of the 8-critical set.
This script replaces the hypothesis by exactly that:

    HoleFree G := for every 8-critical U and optimal state (h, A, R) of U, no 6-clique Q contains h in one
                  of three ways (HoleCfg): d_A(h) = 5; or Q inside A + h; or Q = h + N_R(h) + two vertices.

Nothing else in the proof changes.  Usage: holefree_patch.py <path to proofs/k6-free>.  Fails if the text it
expects is not there.  The proof itself is not ours and is not stored in this repository.
"""
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
OLD, NEW = "(hK : G.CliqueFree 6)", "(hK : HoleFree G)"
DEF = """/-- (Added by holefree_patch.py.)  The three ways in which the proof meets a 6-clique `Q` through the
hole `h` of a state `(h, A, R)`: the hole has exactly five neighbours in `A`; or `Q` lies inside `A + h`;
or `Q` is the hole, its neighbours in `R`, and two more vertices. -/
def HoleCfg (G : SimpleGraph V) [DecidableRel G.Adj] (h : V) (A R Q : Finset V) : Prop :=
  degIn G A h = 5 ∨ Q ⊆ insert h A ∨ ∃ p t : V, Q = insert t (insert p (insert h (anchors G R h)))

/-- (Added by holefree_patch.py.)  No hole of an optimal state of an 8-critical set lies in a 6-clique
in one of the three ways of `HoleCfg`. -/
def HoleFree (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U → Optimal G U h A R →
    ∀ Q : Finset V, h ∈ Q → G.IsNClique 6 Q → ¬ HoleCfg G h A R Q

omit [DecidableRel G.Adj] in
/-- (Added.)  A clique inside a `k`-colourable set has at most `k` vertices. -/
theorem card_le_of_clique_colOn {S Q : Finset V} {k : ℕ} (hS : ColOn G S k) (hQS : Q ⊆ S)
    (hQ : G.IsClique (Q : Set V)) : Q.card ≤ k := by
  obtain ⟨c, hc, hne⟩ := hS
  have hinj : Set.InjOn c (Q : Set V) := by
    intro u hu v hv huv
    by_contra hne'
    exact hne u (hQS (mem_coe.mp hu)) v (hQS (mem_coe.mp hv)) (hQ hu hv hne') huv
  have hle : Q.card ≤ (range k).card :=
    card_le_card_of_injOn c (by
      intro u hu
      exact mem_coe.mpr (mem_range.mpr (hc u (hQS (mem_coe.mp hu))))) hinj
  simpa using hle

/-- (Added.)  A 6-clique inside `A + h` contains the hole, since `A` is 5-colourable. -/
theorem hole_mem_of_clique_six {U A R Q : Finset V} {h : V} (hf : Feasible G U h A R)
    (hQJ : Q ⊆ insert h A) (hQ : G.IsNClique 6 Q) : h ∈ Q := by
  by_contra hh
  have hQA : Q ⊆ A := by
    intro x hx
    rcases mem_insert.mp (hQJ hx) with e | hxA
    · exact absurd (e ▸ hx) hh
    · exact hxA
  have h5 := card_le_of_clique_colOn hf.2.2.2.1 hQA hQ.1
  have h6 := hQ.2
  omega

"""
expected = {"BK9/Partition.lean": 12, "BK9/Witnesses.lean": 15, "BK9/Reference.lean": 11, "BK9.lean": 2}
for f, n in expected.items():
    p = root / f
    s = p.read_text()
    assert s.count(OLD) == n, (f, s.count(OLD))
    s = s.replace(OLD, NEW)
    edits = []
    if f == "BK9/Partition.lean":
        edits = [
            ("/-! ### The propagation step -/", DEF + "/-! ### The propagation step -/", 1),
            ("obtain ⟨Q, -, -, hQ, -⟩ := tight_clique (k := 5)", "obtain ⟨Q, -, hhQ, hQ, -⟩ := tight_clique (k := 5)", 1),
            ("obtain ⟨Q, -, hQ⟩ := hM (insert h A)", "obtain ⟨Q, hQJ, hQ⟩ := hM (insert h A)", 1),
            ("    exact hK Q hQ\n  omega", "    exact hK U h A R hU ho Q hhQ hQ (Or.inl heq)\n  omega", 1),
            ("  exact hK Q hQ\n\n", "  exact hK U h A R hU ho Q (hole_mem_of_clique_six ho.1 hQJ hQ) hQ (Or.inr (Or.inl hQJ))\n\n", 1),
        ]
    if f == "BK9/Witnesses.lean":
        edits = [
            ("refine hK (insert t' (insert p (markSet G R' z))) ⟨?_, ?_⟩",
             "refine hK U z A' R' hU ho' (insert t' (insert p (markSet G R' z)))\n      (mem_insert_of_mem (mem_insert_of_mem self_mem_markSet)) ⟨?_, ?_⟩\n      (Or.inr (Or.inr ⟨p, t', rfl⟩))", 1),
        ]
    for a, b, k in edits:
        assert s.count(a) == k, (f, a, s.count(a))
        s = s.replace(a, b)
    if f == "BK9.lean":
        i = s.index("/-- The same theorem with no decidability assumptions")
        j = s.rindex("end BK9.K6Free")
        s = s[:i] + s[j:]
    assert "exact hK Q hQ" not in s, f
    p.write_text(s)
    print("patched", f, n)
