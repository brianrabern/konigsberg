import Seven.Eight

/-!
# The proof skeleton, as one theorem

`docs/PROOF_SKELETON.md` in bkdb reduces the Borodin–Kostochka statement at maximum degree 9 to two
goals about a minimum-order counterexample `F`:

* `GoalA` (line 6.4): if `F` has an 8-clique, then for some 8-clique `Q` some 8-colouring of `F - Q`
  has no colour seen by all of `Q` and no seven vertices of `Q` seeing exactly the same two colours.
* `GoalB` (line 7.4): if `F` has no 8-clique, then for some 7-clique `Q` some 8-colouring of `F - Q`
  has no two colours each seen by all of `Q` and no six vertices of `Q` seeing exactly the same three
  colours.

`statement_iff_goals : Statement ↔ GoalA ∧ GoalB`.  The direction from the goals is the skeleton
(lines 5 to 8); the other direction is trivial (if the statement holds there is no counterexample) and
is recorded to show that the goals ask for nothing more than the statement.
-/

open Finset

namespace BK9.Reverse.Eight

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex of a 7-clique has at most three neighbours outside it (line 7.2). -/
theorem out_card_le_seven (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V} (hQ : G.IsNClique 7 Q)
    {q : V} (hq : q ∈ Q) : (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 3 := by
  have hsub : Q.erase q ∪ (univ.filter fun x => x ∉ Q ∧ G.Adj q x) ⊆ G.neighborFinset q := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp hx with h | h
    · exact hQ.1 (mem_coe.mpr hq) (mem_coe.mpr (mem_erase.mp h).2)
        (fun e => (mem_erase.mp h).1 e.symm)
    · exact (mem_filter.mp h).2.2
  have hdisj : Disjoint (Q.erase q) (univ.filter fun x => x ∉ Q ∧ G.Adj q x) := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_filter.mp hx').2.1 (mem_erase.mp hx).2
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hq, hQ.2,
    SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := hdeg q
  omega

/-- The condition of line 6.3 on a colouring `φ` of the outside of an 8-set `Q`: proper outside `Q`,
no colour seen by all of `Q`, no seven vertices of `Q` seeing exactly the same two colours. -/
def GoodEight (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (φ : V → Fin 8) : Prop :=
  (∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v) ∧
  (¬ ∃ a : Fin 8, ∀ q ∈ Q, a ∈ Attach.seen G Q φ q) ∧
  (¬ ∃ S ⊆ Q, S.card = 7 ∧ ∃ C : Finset (Fin 8), C.card = 2 ∧ ∀ q ∈ S, Attach.seen G Q φ q = C)

/-- The condition of line 7.3 on a colouring `φ` of the outside of a 7-set `Q`: proper outside `Q`,
no two colours each seen by all of `Q`, no six vertices of `Q` seeing exactly the same three
colours. -/
def GoodSeven (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (φ : V → Fin 8) : Prop :=
  (∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v) ∧
  (¬ ∃ a b : Fin 8, a ≠ b ∧ ∀ q ∈ Q, a ∈ Attach.seen G Q φ q ∧ b ∈ Attach.seen G Q φ q) ∧
  (¬ ∃ S ⊆ Q, S.card = 6 ∧ ∃ C : Finset (Fin 8), C.card = 3 ∧ ∀ q ∈ S, Attach.seen G Q φ q = C)

/-- **Goal A** (line 6.4). -/
def GoalA : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    Minimum F → ¬ F.CliqueFree 8 → ∃ Q, F.IsNClique 8 Q ∧ ∃ φ : W → Fin 8, GoodEight F Q φ

/-- **Goal B** (line 7.4). -/
def GoalB : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
    Minimum F → F.CliqueFree 8 → ∃ Q, F.IsNClique 7 Q ∧ ∃ φ : W → Fin 8, GoodSeven F Q φ

/-- Lines 6.3 and 6.5: a good colouring of the outside of an 8-clique extends. -/
theorem colorable_of_goodEight (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V}
    (hQ : G.IsNClique 8 Q) {φ : V → Fin 8} (h : GoodEight G Q φ) : G.Colorable 8 := by
  by_contra hG
  obtain ⟨hφ, h1, h2⟩ := h
  rcases Attach.k8_alternative Q hQ.card_eq (fun q hq => out_card_le hdeg hQ hq) φ hφ hG with
    h | h
  · exact h1 h
  · exact h2 h

/-- Lines 7.3 and 7.5: a good colouring of the outside of a 7-clique extends. -/
theorem colorable_of_goodSeven (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V}
    (hQ : G.IsNClique 7 Q) {φ : V → Fin 8} (h : GoodSeven G Q φ) : G.Colorable 8 := by
  by_contra hG
  obtain ⟨hφ, h1, h2⟩ := h
  rcases Attach.k7_alternative Q hQ.card_eq (fun q hq => out_card_le_seven hdeg hQ hq) φ hφ hG
    with h | h
  · exact h1 h
  · exact h2 h

/-- Case A of the skeleton: Goal A excludes an 8-clique. -/
theorem excludes_eight_of_goalA (hA : GoalA) : Excludes 8 := by
  intro W _ _ F _ g _
  by_contra hne
  obtain ⟨Q, hQ, φ, hgood⟩ := hA W F g hne
  exact g.not_colorable (colorable_of_goodEight g.degree_le hQ hgood)

/-- Case B of the skeleton: Goal B is contradictory when there is no 8-clique. -/
theorem excludes_seven_of_goalB (hB : GoalB) : Excludes 7 := by
  intro W _ _ F _ g hfree
  exfalso
  obtain ⟨Q, hQ, φ, hgood⟩ := hB W F g hfree
  exact g.not_colorable (colorable_of_goodSeven g.degree_le hQ hgood)

/-- **The skeleton.**  Goal A and Goal B give the Borodin–Kostochka statement at maximum degree 9. -/
theorem statement_of_goals (hA : GoalA) (hB : GoalB) : Statement :=
  remaining.mpr ⟨excludes_seven_of_goalB hB, excludes_eight_of_goalA hA⟩

/-- **The two goals are equivalent to the statement.** -/
theorem statement_iff_goals : Statement ↔ GoalA ∧ GoalB := by
  constructor
  · intro h
    constructor
    · intro W _ _ F _ g _
      exact absurd (h W F g.degree_le g.cliqueFree) g.not_colorable
    · intro W _ _ F _ g _
      exact absurd (h W F g.degree_le g.cliqueFree) g.not_colorable
  · rintro ⟨hA, hB⟩
    exact statement_of_goals hA hB

/-- Line 4 in use: it is enough to find a good colouring for every 7-clique, because a minimum-order
counterexample has one (`minimum_seven`). -/
theorem goalB_of_forall
    (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
      Minimum F → F.CliqueFree 8 → ∀ Q, F.IsNClique 7 Q → ∃ φ : W → Fin 8, GoodSeven F Q φ) :
    GoalB := by
  intro W _ _ F _ g hfree
  obtain ⟨Q, hQ⟩ := minimum_seven g
  exact ⟨Q, hQ, h W F g hfree Q hQ⟩

/-! ## The spread criterion: sharper targets that imply the two goals -/

/-- If the colouring is proper outside an 8-set `Q` and every colour is seen by at most six
vertices of `Q`, the colouring is good.  (Both failure patterns need a colour seen by seven.) -/
theorem goodEight_of_spread {Q : Finset V} (hcard : Q.card = 8) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v)
    (hs : ∀ c : Fin 8, (Q.filter fun q => c ∈ Attach.seen G Q φ q).card ≤ 6) :
    GoodEight G Q φ := by
  unfold GoodEight
  refine ⟨hφ, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    have h : Q.filter (fun q => a ∈ Attach.seen G Q φ q) = Q := filter_true_of_mem ha
    have h2 := hs a
    rw [h, hcard] at h2
    omega
  · rintro ⟨S, hS, hS7, C, hC2, hC⟩
    obtain ⟨a, haC⟩ : C.Nonempty := card_pos.mp (by omega)
    have hsub : S ⊆ Q.filter (fun q => a ∈ Attach.seen G Q φ q) := by
      intro q hq
      rw [mem_filter]
      exact ⟨hS hq, by rw [hC q hq]; exact haC⟩
    have h1 := card_le_card hsub
    have h2 := hs a
    omega

/-- The same at a 7-set: every colour seen by at most five vertices of `Q` is enough. -/
theorem goodSeven_of_spread {Q : Finset V} (hcard : Q.card = 7) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v)
    (hs : ∀ c : Fin 8, (Q.filter fun q => c ∈ Attach.seen G Q φ q).card ≤ 5) :
    GoodSeven G Q φ := by
  unfold GoodSeven
  refine ⟨hφ, ?_, ?_⟩
  · rintro ⟨a, b, -, hab⟩
    have h : Q.filter (fun q => a ∈ Attach.seen G Q φ q) = Q :=
      filter_true_of_mem fun q hq => (hab q hq).1
    have h2 := hs a
    rw [h, hcard] at h2
    omega
  · rintro ⟨S, hS, hS6, C, hC3, hC⟩
    obtain ⟨a, haC⟩ : C.Nonempty := card_pos.mp (by omega)
    have hsub : S ⊆ Q.filter (fun q => a ∈ Attach.seen G Q φ q) := by
      intro q hq
      rw [mem_filter]
      exact ⟨hS hq, by rw [hC q hq]; exact haC⟩
    have h1 := card_le_card hsub
    have h2 := hs a
    omega

/-- **Goal A′ implies Goal A.**  Goal A′: some 8-clique and some 8-colouring of the rest in which
every colour is seen by at most six vertices of the clique. -/
theorem goalA_of_spread
    (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
      Minimum F → ¬ F.CliqueFree 8 → ∃ Q, F.IsNClique 8 Q ∧ ∃ φ : W → Fin 8,
        (∀ u v, u ∉ Q → v ∉ Q → F.Adj u v → φ u ≠ φ v) ∧
        ∀ c : Fin 8, (Q.filter fun q => c ∈ Attach.seen F Q φ q).card ≤ 6) : GoalA := by
  intro W _ _ F _ g hfree
  obtain ⟨Q, hQ, φ, hφ, hs⟩ := h W F g hfree
  exact ⟨Q, hQ, φ, goodEight_of_spread hQ.card_eq φ hφ hs⟩

/-- **Goal B′ implies Goal B**, with five in place of six. -/
theorem goalB_of_spread
    (h : ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
      Minimum F → F.CliqueFree 8 → ∃ Q, F.IsNClique 7 Q ∧ ∃ φ : W → Fin 8,
        (∀ u v, u ∉ Q → v ∉ Q → F.Adj u v → φ u ≠ φ v) ∧
        ∀ c : Fin 8, (Q.filter fun q => c ∈ Attach.seen F Q φ q).card ≤ 5) : GoalB := by
  intro W _ _ F _ g hfree
  obtain ⟨Q, hQ, φ, hφ, hs⟩ := h W F g hfree
  exact ⟨Q, hQ, φ, goodSeven_of_spread hQ.card_eq φ hφ hs⟩

end BK9.Reverse.Eight
