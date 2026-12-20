import BK9

/-!
# The term in `|A|` of the cost is free

Built on `proofs/k6-free` of cvlessis/bkdb (commit a55194f) after `holefree_patch.py` and `pen_patch.py`.
The second patch replaces the term `- 4 |A|` of the cost by an arbitrary function of `|A|`.

* `exists_weighted_optimal_hole_in_K6`: let `w : ℕ → ℤ` be any function.  If `Δ ≤ 9` and `G` is not
  8-colourable, some 8-critical set `U` has a state `(h, A, R)` that minimises `2e(A) + 2e(R) + w |A|`
  over all states of `U` and whose hole lies in a 6-clique.
* `colorable_of_cliqueFree_six''`: the original theorem again.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **A 6-clique through the hole of a state that is optimal for any chosen term in `|A|`.** -/
theorem exists_weighted_optimal_hole_in_K6 (w : ℕ → ℤ) (hΔ : ∀ v, G.degree v ≤ 9)
    (hno : ¬ G.Colorable 8) :
    ∃ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U ∧ Feasible G U h A R ∧
      (∀ h' A' R', Feasible G U h' A' R' →
        (e2 G A : ℤ) + (e2 G R : ℤ) + w A.card ≤ (e2 G A' : ℤ) + (e2 G R' : ℤ) + w A'.card) ∧
      ∃ Q : Finset V, G.IsNClique 6 Q ∧ h ∈ Q := by
  letI : Pen V := ⟨w⟩
  by_contra hcon
  exact hno (colorable_of_cliqueFree_six hΔ fun U h A R hU ho Q hhQ hQ _ =>
    hcon ⟨U, h, A, R, hU, ho.1, fun h' A' R' hf => ho.2 h' A' R' hf, Q, hQ, hhQ⟩)

/-- The theorem of `proofs/k6-free`, recovered from its twice patched form. -/
theorem colorable_of_cliqueFree_six'' (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 := by
  letI : Pen V := ⟨fun n => -4 * (n : ℤ)⟩
  exact colorable_of_cliqueFree_six hΔ fun _ _ _ _ _ _ Q _ hQ _ => hK Q hQ

end BK9.K6Free
