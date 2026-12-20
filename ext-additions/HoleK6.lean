import BK9

/-!
# A 6-clique through the hole of an optimal state

Built on `proofs/k6-free` of cvlessis/bkdb (commit a55194f) after `holefree_patch.py`, which replaces the
hypothesis `G.CliqueFree 6` of that proof by the weaker `HoleFree G` (no optimal state of an 8-critical set has
a 6-clique inside `A + h`) and changes nothing else.

* `colorable_of_cliqueFree_six'`: the original theorem follows from the patched one.
* `exists_optimal_K6`: if `Δ ≤ 9` and `G` is not 8-colourable, some optimal state `(h, A, R)` of an 8-critical
  set has a 6-clique inside `A + h`.
* `hole_mem_K6`: such a clique contains the hole.
* `exists_optimal_hole_K6`: so the hole is joined to a 5-clique inside `A`, and has three neighbours in `R`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem holeFree_of_cliqueFree (hK : G.CliqueFree 6) : HoleFree G :=
  fun _ _ _ _ _ _ Q _ hQ => hK Q hQ

/-- The theorem of `proofs/k6-free`, recovered from its patched form. -/
theorem colorable_of_cliqueFree_six' (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 :=
  colorable_of_cliqueFree_six hΔ (holeFree_of_cliqueFree hK)

/-- A clique inside a `k`-colourable set has at most `k` vertices. -/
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

/-- **Some optimal state has a 6-clique inside `A + h`.** -/
theorem exists_optimal_K6 (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    ∃ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U ∧ Optimal G U h A R ∧
      ∃ Q : Finset V, Q ⊆ insert h A ∧ G.IsNClique 6 Q := by
  by_contra hcon
  exact hno (colorable_of_cliqueFree_six hΔ fun U h A R hU ho Q hQJ hQ =>
    hcon ⟨U, h, A, R, hU, ho, Q, hQJ, hQ⟩)

/-- A 6-clique inside `A + h` contains the hole, since `A` is 5-colourable. -/
theorem hole_mem_K6 {U A R Q : Finset V} {h : V} (hf : Feasible G U h A R)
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

/-- **A 6-clique through an optimal hole.**  If `Δ ≤ 9` and `G` is not 8-colourable, some optimal
state `(h, A, R)` of an 8-critical set has its hole joined to all of a 5-clique inside `A`, and the
hole has at least three neighbours in `R`. -/
theorem exists_optimal_hole_K6 (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    ∃ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U ∧ Optimal G U h A R ∧
      ∃ K : Finset V, K ⊆ A ∧ G.IsNClique 5 K ∧ (∀ x ∈ K, G.Adj h x) ∧ 3 ≤ degIn G R h := by
  obtain ⟨U, h, A, R, hU, ho, Q, hQJ, hQ⟩ := exists_optimal_K6 hΔ hno
  have hh := hole_mem_K6 ho.1 hQJ hQ
  refine ⟨U, h, A, R, hU, ho, Q.erase h, ?_, ⟨?_, ?_⟩, ?_, ho.1.three_le hU⟩
  · intro x hx
    rcases mem_insert.mp (hQJ (mem_erase.mp hx).2) with e | hxA
    · exact absurd e (mem_erase.mp hx).1
    · exact hxA
  · intro u hu v hv huv
    exact hQ.1 (mem_coe.mpr (mem_erase.mp (mem_coe.mp hu)).2)
      (mem_coe.mpr (mem_erase.mp (mem_coe.mp hv)).2) huv
  · have hc := card_erase_of_mem hh
    have h6 := hQ.2
    omega
  · intro x hx
    exact hQ.1 (mem_coe.mpr hh) (mem_coe.mpr (mem_erase.mp hx).2) (Ne.symm (mem_erase.mp hx).1)

end BK9.K6Free
