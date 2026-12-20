/-
Sanity checks for `Witness.lean`: the hypotheses of the lemmas are jointly satisfiable.

MACHINE-WRITTEN, KERNEL-CHECKED.  Core Lean only; the same text is `lean/BK/WitnessSanity.lean`
in the bkdb repository.  The model is the complete graph K9 on `Fin 9` (adjacency `≠`), which has no
proper colouring with 3 + 3 + 2 colours (`noCol9`, by counting).  In K9 every vertex sees the other
eight split as 3 + 3 + 2, each part a clique, so views exist; the lemmas then return a K6 of K9.
This shows only that no lemma is true for lack of models of its hypotheses.  It says nothing about
graphs without a K6.
-/
import Konigsberg.Areas.Coloring.Mozhan.Witness

namespace Konigsberg.Areas.Coloring.Mozhan

open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

/-- K9. -/
abbrev adj9 : Fin 9 → Fin 9 → Prop := fun a b => a ≠ b

theorem adj9_symm : ∀ x y, adj9 x y → adj9 y x := fun _ _ h e => h e.symm

theorem adj9_irrefl : ∀ x, ¬ adj9 x x := fun _ h => h rfl

theorem all8 : ∀ x : Sum (Fin 3) (Sum (Fin 3) (Fin 2)), x ∈
      [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
        Sum.inr (Sum.inl 2), Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)] := by
  intro x
  rcases x with x | x | x <;> revert x <;> decide

/-- K9 has no proper colouring with the eight colours `Fin 3 ⊕ Fin 3 ⊕ Fin 2`. -/
theorem noCol9 : NoCol adj9 (Sum (Fin 3) (Sum (Fin 3) (Fin 2))) := by
  intro ⟨c, hc⟩
  have hnd : [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, not_false⟩⟩ <;>
      (apply hc; decide)
  have hlen := hnd.length_le_of_subset (fun x _ => all8 x)
  simp at hlen

/-! Vertices for Lemma S: e = 0, v = 1, n = 2, g = 3, r = 4, w = 5. -/

@[reducible] def sA : View adj9 (Fin 3) (Fin 3) (Fin 2) 3 where
  P0 := fun z => z = 2 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 1
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sB : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 2 ∨ z = 3 ∨ z = 4
  P1 := fun z => z = 5 ∨ z = 6 ∨ z = 7
  P2 := fun z => z = 0 ∨ z = 8
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 3 then 1 else 2
  c1 := fun z => if z = 5 then 0 else if z = 6 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sCv : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 2 ∨ z = 6 ∨ z = 7
  P2 := fun z => z = 0 ∨ z = 8
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 2 then 0 else if z = 6 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sCe : View adj9 (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 2 ∨ z = 6 ∨ z = 7
  P2 := fun z => z = 1 ∨ z = 8
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 2 then 0 else if z = 6 then 1 else 2
  c2 := fun z => if z = 1 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

/-- The hypotheses of `lemma_S` hold in K9. -/
example : IsK6 adj9 0 1 2 3 4 5 :=
  lemma_S adj9_symm adj9_irrefl noCol9 (0 : Fin 2) 1 (by decide) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    sA 1 ⟨by decide, by decide, by decide⟩ (by decide)
    sB ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨2, 3, 4, 4, by decide⟩
    sCv ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩
    sCe ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩

/-! Vertices for 6-S(b) and D4: e1 = 0, e2 = 1, r1 = 2, r2 = 3, r3 = 4, x = 5. -/

@[reducible] def sW : View adj9 (Fin 3) (Fin 3) (Fin 2) 2 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 1
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

/-- The hypotheses of `lemma_D4` hold in K9 (first alternative of the count for `e1` and `e2`). -/
example : IsK6 adj9 0 1 2 3 4 5 :=
  lemma_D4 adj9_symm adj9_irrefl noCol9 (0 : Fin 2) 1 (by decide) (0 : Fin 3) 1 2
    (by decide) (by decide) (by decide)
    0 1 2 3 4 5 0 2 2 6 6 2 2 6 6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    sW ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩
    (by decide) (by decide) (by decide)
    (by decide)
    (by decide)
    (Or.inl (by decide)) (Or.inl (by decide))

/-! Vertices for Lemma S′: d = 0, d' = 1, e = 2, u1 = 3, u2 = 4, r = 5. -/

@[reducible] def sU1 : View adj9 (Fin 3) (Fin 3) (Fin 2) 3 where
  P0 := fun z => z = 2 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 1
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sU2 : View adj9 (Fin 3) (Fin 3) (Fin 2) 4 where
  P0 := fun z => z = 2 ∨ z = 3 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 1
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 3 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sD : View adj9 (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 1 ∨ z = 2
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 1 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def sD' : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 2
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

/-- The hypotheses of `lemma_S'` hold in K9. -/
example : IsK6 adj9 0 1 2 3 4 5 :=
  lemma_S' adj9_symm adj9_irrefl noCol9 (0 : Fin 2) 1 (by decide) 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    sU1 ⟨by decide, by decide, by decide⟩ ⟨0, 1, by decide⟩
    (Or.inl (by decide))
    sU2 ⟨by decide, by decide, by decide⟩ ⟨0, 1, by decide⟩
    (Or.inl (by decide))
    sD ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩
    sD' ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩

/-! Lemma K: e = 0, e' = 1, v = 2, x = 3, y = 4, v' = 5.  Lemma X: p, q, s = 0, 1, 2 and the
club o, w, c = 3, 4, 5. -/

@[reducible] def kE2 : View adj9 (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 2 ∨ z = 5 ∨ z = 3
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 1 ∨ z = 4
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 5 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 1 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def kE1 : View adj9 (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 2 ∨ z = 3 ∨ z = 4
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 1 ∨ z = 5
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 3 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 1 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def kF2 : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 2 ∨ z = 5 ∨ z = 3
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 4
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 5 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def kF1 : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 2 ∨ z = 3 ∨ z = 4
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 5
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 2 then 0 else if z = 3 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

/-- The hypotheses of `lemma_K` hold in K9. -/
example : IsK6 adj9 0 1 2 3 4 5 :=
  lemma_K adj9_symm adj9_irrefl noCol9 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    kE2 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨2, 5, 3, 3, by decide⟩
    kE1 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨2, 3, 4, 4, by decide⟩
    kF2 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨2, 5, 3, 3, by decide⟩
    kF1 ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨2, 3, 4, 4, by decide⟩

@[reducible] def xP : View adj9 (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 1 ∨ z = 2
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 1 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def xQ : View adj9 (Fin 3) (Fin 3) (Fin 2) 1 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 2
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

@[reducible] def xS : View adj9 (Fin 3) (Fin 3) (Fin 2) 2 where
  P0 := fun z => z = 3 ∨ z = 4 ∨ z = 5
  P1 := fun z => z = 6 ∨ z = 7 ∨ z = 8
  P2 := fun z => z = 0 ∨ z = 1
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 3 then 0 else if z = 4 then 1 else 2
  c1 := fun z => if z = 6 then 0 else if z = 7 then 1 else 2
  c2 := fun z => if z = 0 then 0 else 1
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

/-- The hypotheses of `lemma_X` hold in K9. -/
example : IsK6 adj9 0 1 2 3 4 5 :=
  lemma_X adj9_symm adj9_irrefl noCol9 0 1 2 3 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    xP ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩
    xQ ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩
    xS ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨3, 4, 5, 5, by decide⟩

/-! The hypothesis `NoCol` is needed.  In the graph on `Fin 9` whose edges are the triangle
1, 2, 3 and 0 – 1, 0 – 2, the vertex 0 has a view in which {1, 2, 3} is a K3 whole component, it
has two neighbours there, and it is not adjacent to the third.  (The graph is 3-colourable.) -/

abbrev adjT : Fin 9 → Fin 9 → Prop :=
  fun a b => (a.val ≤ 3 ∧ b.val ≤ 3 ∧ a ≠ b) ∧ ¬ (a = 0 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 0)

@[reducible] def vT : View adjT (Fin 3) (Fin 3) (Fin 2) 0 where
  P0 := fun z => z = 1 ∨ z = 2 ∨ z = 3
  P1 := fun z => z = 4 ∨ z = 5 ∨ z = 6
  P2 := fun z => z = 7 ∨ z = 8
  cover := by decide
  hu0 := by decide
  hu2 := by decide
  c0 := fun z => if z = 1 then 0 else if z = 2 then 1 else 2
  c1 := fun _ => 0
  c2 := fun _ => 0
  h0 := by unfold ProperOn; decide
  h1 := by unfold ProperOn; decide
  h2 := by unfold ProperOn; decide

example : (∀ x y, adjT x y → adjT y x) ∧ (∀ x, ¬ adjT x x) ∧ vT.IsClub 1 2 3 ∧ vT.Deg0Le4 ∧
    adjT 0 1 ∧ adjT 0 2 ∧ ¬ adjT 0 3 :=
  ⟨by decide, by decide,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨1, 2, 2, 2, by decide⟩, by decide, by decide, by decide⟩

end Konigsberg.Areas.Coloring.Mozhan
