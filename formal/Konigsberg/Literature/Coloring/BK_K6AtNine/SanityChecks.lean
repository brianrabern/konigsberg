/-
Sanity checks for BK_K6AtNine.
Does not invoke the open theorem.
-/
import Konigsberg.Literature.Coloring.BK_K6AtNine.Statements
import Konigsberg.Literature.SanityLib

namespace Konigsberg.Literature.Coloring.BK_K6AtNine

open SimpleGraph Konigsberg.Areas.Coloring Konigsberg.Literature.SanityLib

private abbrev G₁₀ := completeGraph (Fin 10)

/-- Hypothesis probe: K₁₀ has Δ = 9, so the degree hypothesis is satisfiable. -/
example : G₁₀.maxDegree = 9 := by decide

/-- Conclusion probe on K₁₀ (Δ = 9, ω = 10): the conclusion holds there. -/
example : 6 ≤ G₁₀.cliqueNum := by
  have hω : G₁₀.cliqueNum = 10 := cliqueNum_completeGraph_fin 10
  omega

end Konigsberg.Literature.Coloring.BK_K6AtNine
