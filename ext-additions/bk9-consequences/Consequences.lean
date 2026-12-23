import AllDegrees
import ConsequencesOf
import Sharp
import BrooksLean.Brooks

/-!
# Consequences of the Borodin–Kostochka theorem

The statements of `ConsequencesOf.lean` with the theorem of `AllDegrees.lean` supplied, and Brooks' theorem
(`BrooksLean`) next to it. That nine cannot be lowered is `BK9.Sharp.eight_fails` in `Sharp.lean`.
-/

namespace BK9.Consequences

open SimpleGraph

/-- The hypothesis of `ConsequencesOf.lean` is the theorem of `AllDegrees.lean`. -/
theorem all_degrees : BK9.Of.Statement := by
  intro k hk V _ _ G _ hdeg hfree
  exact BK9.borodin_kostochka k hk V G hdeg hfree

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Borodin–Kostochka, usual form.** If Δ ≥ 9 then χ ≤ max{ω, Δ − 1}. -/
theorem chromaticNumber_le_max (hΔ : 9 ≤ G.maxDegree) :
    G.chromaticNumber ≤ ((max G.cliqueNum (G.maxDegree - 1) : ℕ) : ℕ∞) :=
  BK9.Of.chromaticNumber_le_max G all_degrees hΔ

/-- **Conjecture 1 of Cranston and Rabern for Δ ≥ 9.** If χ ≥ Δ ≥ 9 there is a clique on Δ − 3 vertices. -/
theorem exists_clique_maxDegree_sub_three (hΔ : 9 ≤ G.maxDegree)
    (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique (G.maxDegree - 3) s :=
  BK9.Of.exists_clique_maxDegree_sub_three G all_degrees hΔ hχ

/-- If χ ≥ Δ = 9 the graph contains a triangle joined to six further vertices. -/
theorem exists_triangle_joined_to_six (hΔ : G.maxDegree = 9) (hχ : (9 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ T S : Finset V, T.card = 3 ∧ S.card = 6 ∧ Disjoint T S ∧ G.IsClique (T : Set V) ∧
      ∀ t ∈ T, ∀ x ∈ S, G.Adj t x :=
  BK9.Of.exists_triangle_joined_to_six G all_degrees hΔ hχ

/-- **Reed's conjecture when ω ≥ Δ − 4 and Δ ≥ 9**: χ ≤ ⌈(ω + Δ + 1)/2⌉. -/
theorem reed_bound (hΔ : 9 ≤ G.maxDegree) (hω : G.maxDegree ≤ G.cliqueNum + 4) :
    G.chromaticNumber ≤ (((G.cliqueNum + G.maxDegree + 2) / 2 : ℕ) : ℕ∞) :=
  BK9.Of.reed_bound G all_degrees hΔ hω

/-- **Brooks and Borodin–Kostochka side by side**, for Δ ≥ 9: without a clique on Δ + 1 vertices there are
Δ colours, and without a clique on Δ vertices there are Δ − 1. -/
theorem brooks_and_borodin_kostochka (hΔ : 9 ≤ G.maxDegree) :
    (G.CliqueFree (G.maxDegree + 1) → G.Colorable G.maxDegree) ∧
      (G.CliqueFree G.maxDegree → G.Colorable (G.maxDegree - 1)) := by
  constructor
  · intro hfree
    by_contra hcol
    rcases SimpleGraph.brooks G hcol with h | ⟨h, _⟩
    · exact h hfree
    · omega
  · intro hfree
    exact BK9.borodin_kostochka G.maxDegree hΔ V G (fun v => G.degree_le_maxDegree v) hfree

end BK9.Consequences
