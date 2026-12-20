import BK9

/-!
# A 6-clique through the hole of an optimal state

Built on `proofs/k6-free` of cvlessis/bkdb (commit a55194f) after `holefree_patch.py`.  That proof assumes
`G.CliqueFree 6` and uses it three times, each time for a 6-clique that contains the hole of an optimal state
of the 8-critical set.  The patch replaces the hypothesis by `HoleFree G` (no hole of an optimal state of an
8-critical set lies in a 6-clique) and changes nothing else.

* `colorable_of_cliqueFree_six'`: the original theorem follows from the patched one.
* `exists_optimal_hole_in_K6`: if `Δ ≤ 9` and `G` is not 8-colourable, then some 8-critical set has an optimal
  state `(h, A, R)` whose hole lies in a 6-clique `Q`, in one of three ways (`HoleCfg`): the hole has exactly
  five neighbours in `A`; or `Q ⊆ A + h`; or `Q` consists of `h`, its neighbours in `R`, and two more vertices.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
theorem holeFree_of_cliqueFree (hK : G.CliqueFree 6) : HoleFree G :=
  fun _ _ _ _ _ _ Q _ hQ _ => hK Q hQ

/-- The theorem of `proofs/k6-free`, recovered from its patched form. -/
theorem colorable_of_cliqueFree_six' (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 6) :
    G.Colorable 8 :=
  colorable_of_cliqueFree_six hΔ (holeFree_of_cliqueFree hK)

/-- **A 6-clique through an optimal hole.**  If every degree is at most nine and `G` is not
8-colourable, then some 8-critical set `U` has an optimal state `(h, A, R)` whose hole `h` lies in a
6-clique of `G`. -/
theorem exists_optimal_hole_in_K6 (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    ∃ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U ∧ Optimal G U h A R ∧
      ∃ Q : Finset V, G.IsNClique 6 Q ∧ h ∈ Q ∧ HoleCfg G h A R Q := by
  by_contra hcon
  exact hno (colorable_of_cliqueFree_six hΔ fun U h A R hU ho Q hhQ hQ hc =>
    hcon ⟨U, h, A, R, hU, ho, Q, hQ, hhQ, hc⟩)

end BK9.K6Free
