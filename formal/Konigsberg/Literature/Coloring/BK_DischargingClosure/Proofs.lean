/-
Proofs for BK_DischargingClosure.

`reducible_and_unavoidable_imp_no_counterexample` is the logical close:
if a D-critical K_D-free graph both avoids 𝒞 (`¬ Meets G`) and must meet 𝒞,
that graph cannot exist. The deep work is discharging `hred` / `hunav` for a
concrete 𝒞; this lemma is the composition.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Konigsberg.Areas.Coloring.Basic

namespace Konigsberg.Literature.Coloring.BK_DischargingClosure

open SimpleGraph Konigsberg.Areas.Coloring

/-- No D-critical K_D-free graph exists. -/
def NoCriticalKDFree (D : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ¬ (KCritical G D ∧ G.cliqueNum < D)

/-- **reducible_and_unavoidable_imp_no_counterexample**
    (`BK.reducible_and_unavoidable_imp_no_counterexample`).

`Meets G` means `G` contains some member of the forbidden set 𝒞.
Reducibility: this D-critical K_D-free graph fails `Meets`.
Unavoidability: it satisfies `Meets`.
Hence `False` — no such `G` exists. -/
theorem reducible_and_unavoidable_imp_no_counterexample
    {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (D : ℕ) (Meets : SimpleGraph V → Prop)
    (hcrit : KCritical G D) (hω : G.cliqueNum < D)
    (hred : ¬ Meets G) (hunav : Meets G) : False := by
  have _ := hcrit
  have _ := hω
  exact hred hunav

end Konigsberg.Literature.Coloring.BK_DischargingClosure
