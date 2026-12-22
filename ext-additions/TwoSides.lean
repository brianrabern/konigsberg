import Seven.Skeleton

/-!
# The two-sides route, top level

Chris's candidate proof (A353 v2, `proofs/bk9-candidates/A353-v2.pdf` in bkdb) does not split on the
largest clique.  It shows that the vertices of a minimum-order counterexample can be divided into two
sets each inducing a 4-colourable graph.  This file records the top of that route:

* `colorable_eight_of_split`: two 4-colourable sides give an 8-colouring (any graph);
* `exists_bad_side`: in a minimum-order counterexample, for every division one side is not 4-colourable;
* `GoalSplit` and `statement_iff_split : Statement ↔ GoalSplit`.

Nothing here is specific to the candidate; it is the frame its chapters have to fill.
-/

namespace BK9.Reverse.Eight

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two 4-colourable sides give an 8-colouring. -/
theorem colorable_eight_of_split {S : Set V}
    (h1 : (G.induce S).Colorable 4) (h2 : (G.induce Sᶜ).Colorable 4) : G.Colorable 8 := by
  classical
  obtain ⟨c1⟩ := h1
  obtain ⟨c2⟩ := h2
  obtain ⟨f, hf1, hf2⟩ : ∃ f : V → Fin 8,
      (∀ v (h : v ∈ S), (f v).val = (c1 ⟨v, h⟩).val) ∧
      (∀ v (h : v ∉ S), (f v).val = (c2 ⟨v, h⟩).val + 4) := by
    refine ⟨fun v => if h : v ∈ S then ⟨(c1 ⟨v, h⟩).val, by have := (c1 ⟨v, h⟩).isLt; omega⟩
      else ⟨(c2 ⟨v, h⟩).val + 4, by have := (c2 ⟨v, h⟩).isLt; omega⟩, ?_, ?_⟩
    · intro v h
      dsimp only
      rw [dif_pos h]
    · intro v h
      dsimp only
      rw [dif_neg h]
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro v w hvw heq
  have e : (f v).val = (f w).val := congrArg Fin.val heq
  by_cases hv : v ∈ S
  · by_cases hw : w ∈ S
    · rw [hf1 v hv, hf1 w hw] at e
      have ha : (G.induce S).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hvw
      exact c1.valid ha (Fin.ext e)
    · rw [hf1 v hv, hf2 w hw] at e
      have := (c1 ⟨v, hv⟩).isLt
      omega
  · by_cases hw : w ∈ S
    · rw [hf2 v hv, hf1 w hw] at e
      have := (c1 ⟨w, hw⟩).isLt
      omega
    · rw [hf2 v hv, hf2 w hw] at e
      have ha : (G.induce Sᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ := hvw
      exact c2.valid ha (Fin.ext (by omega))

/-- In a minimum-order counterexample every division of the vertices has a side that is not
4-colourable.  This is where the candidate's "witness" comes from. -/
theorem exists_bad_side (g : Minimum G) (S : Set V) :
    ¬ (G.induce S).Colorable 4 ∨ ¬ (G.induce Sᶜ).Colorable 4 := by
  by_contra h
  push Not at h
  exact g.not_colorable (colorable_eight_of_split h.1 h.2)

/-- **Goal S.**  Every minimum-order counterexample has a division into two 4-colourable sides. -/
def GoalSplit : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    Minimum F → ∃ S : Set W, (F.induce S).Colorable 4 ∧ (F.induce Sᶜ).Colorable 4

/-- Goal S implies the statement. -/
theorem statement_of_split (h : GoalSplit) : Statement := by
  apply statement_of_goals
  · intro W _ _ F _ g _
    obtain ⟨S, h1, h2⟩ := h W F g
    exact absurd (colorable_eight_of_split h1 h2) g.not_colorable
  · intro W _ _ F _ g _
    obtain ⟨S, h1, h2⟩ := h W F g
    exact absurd (colorable_eight_of_split h1 h2) g.not_colorable

/-- The statement and Goal S are equivalent (the other direction is trivial: no counterexample). -/
theorem statement_iff_split : Statement ↔ GoalSplit := by
  constructor
  · intro h W _ _ F _ g
    exact absurd (h W F g.degree_le g.cliqueFree) g.not_colorable
  · exact statement_of_split

end BK9.Reverse.Eight
