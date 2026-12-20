/-
Sanity checks for CranstonRabern_PartitionColoringLemmas: the definitions are
inhabited and the hypotheses of the lemmas are satisfiable. Core Lean only.
-/
import Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas.Proofs

namespace Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

/-- `ProperOn` is inhabited: on `K₂` (vertices `Fin 2`, adjacency `≠`) the identity
colouring is proper. -/
example : ProperOn (fun a b : Fin 2 => a ≠ b) (fun _ => True) (fun x : Fin 2 => x) := by
  intro x y _ _ h
  exact h

/-- `ProperOn` is not trivially true: a constant colouring of `K₂` is not proper. -/
example : ¬ ProperOn (fun a b : Fin 2 => a ≠ b) (fun _ => True) (fun _ : Fin 2 => (0 : Fin 2)) := by
  intro h
  exact h 0 1 True.intro True.intro (by decide) rfl

/-- Conclusion probe for `extend_le_one` on the empty set of `K₂`: the vertex `0`
has no neighbour in `P = ∅`, and `∅ ∪ {0}` is properly coloured with two colours. -/
example : ∃ c' : Fin 2 → Fin 2, ProperOn (fun a b : Fin 2 => a ≠ b) (fun z => False ∨ z = 0) c' :=
  extend_le_one (fun a b : Fin 2 => a ≠ b) (fun _ _ h => fun e => h e.symm) (fun _ h => h rfl)
    (fun _ => False) (fun x => x) (fun _ _ hx => hx.elim) 0 1 (fun _ hz => hz.elim) 0 1 (by decide)

end Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas
