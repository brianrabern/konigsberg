/-
BK_K6AtNine — stated (milestone M2 of the Borodin–Kostochka programme at Δ = 9).

If Δ(G) = 9 and χ(G) ≥ 9, then ω(G) ≥ 6. The best published bound at Δ = 9 is
ω ≥ 5 (Borodin–Kostochka 1977 range; see Notes.md). `χ ≥ 9` is `¬ Colorable 8`,
as in `CranstonRabern_ChiEqDeltaBigCliques`.

OPEN. There is an unpublished hand argument with a computed step in the bkdb
repository (docs/STATUS.md there); nobody has checked it. Do not cite this
statement as a theorem.

Distinct from `BK_DischargingClosure.borodinKostochka_at_nine`, which asks for
ω ≥ 9: a proof of this statement does not settle that one.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Konigsberg.Areas.Coloring.Basic

namespace Konigsberg.Literature.Coloring.BK_K6AtNine

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **K6 at χ = Δ = 9** (open). If Δ = 9 and χ ≥ 9, then ω ≥ 6. -/
theorem chi_ge_nine_of_delta_nine_implies_omega_ge_six
    (hΔ : G.maxDegree = 9)
    (hχ : ¬ G.Colorable 8) :
    6 ≤ G.cliqueNum := by
  sorry

end Konigsberg.Literature.Coloring.BK_K6AtNine
