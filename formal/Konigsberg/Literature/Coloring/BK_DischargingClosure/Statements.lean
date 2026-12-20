/-
BK_DischargingClosure — discharging counterpart of `reducible_of_fChoosable`.

If every configuration in a finite set 𝒞 is reducible (absent from any
D-critical K_D-free graph) and 𝒞 is unavoidable (every D-critical K_D-free
graph meets 𝒞), then there is no D-critical K_D-free graph.
Hence every graph with Δ = D and ω < D is (D−1)-colorable — Borodin–Kostochka
at D. The live regime is D = 9.

`Meets G` abstracts “G contains some member of 𝒞”. It is a predicate of the
graph, not a free `Prop`: an unconstrained `Contains : Prop` would make the
lemma `¬P ∧ P → False`, independent of G.

The closure theorem is proved in `Proofs.lean`. `borodinKostochka_at_nine` is
the Δ = 9 slice. It is definitionally distinct from
`BorodinKostochka.borodinKostochka` (which is Δ ≥ 9). A kernel proof of the
slice must not settle the general campaign.
-/
import Konigsberg.Literature.Coloring.BK_DischargingClosure.Proofs

namespace Konigsberg.Literature.Coloring.BK_DischargingClosure

open SimpleGraph Konigsberg.Areas.Coloring

variable {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Borodin–Kostochka at Δ = 9.** Every graph with Δ = 9 is
(max{8, ω})-colorable.

Distinct from `borodinKostochka` (Δ ≥ 9). Open. A durable `lean_prove` of this
statement is a Δ = 9 milestone, not general-campaign settlement. -/
theorem borodinKostochka_at_nine (hΔ : G.maxDegree = 9) :
    G.Colorable (max 8 G.cliqueNum) := by
  sorry

end Konigsberg.Literature.Coloring.BK_DischargingClosure
