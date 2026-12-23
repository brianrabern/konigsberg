import Mathlib

/-!
# Consequences of the Borodin–Kostochka theorem, derived from its statement

Everything here takes the statement proved in `AllDegrees.lean` as a hypothesis (`Statement`), so this
file needs Mathlib only. `Consequences.lean` supplies the proof of the hypothesis.

* `chromaticNumber_le_max`: χ ≤ max{ω, Δ − 1} when Δ ≥ 9 (the usual form of the conjecture).
* `exists_clique_maxDegree`: χ ≥ Δ ≥ 9 forces a clique on Δ vertices.
* `exists_clique_maxDegree_sub_three`: hence a clique on Δ − 3 vertices
  (Conjecture 1 of Cranston and Rabern, "Graphs with χ = Δ have big cliques", for every Δ ≥ 9).
* `exists_triangle_joined_to_six`: χ ≥ Δ = 9 forces a triangle joined to six further vertices
  (the form Cranston and Rabern proved equivalent to the conjecture).
* `reed_bound`: χ ≤ ⌈(ω + Δ + 1)/2⌉ when Δ ≥ 9 and ω ≥ Δ − 4 (these cases of Reed's conjecture).
-/

namespace BK9.Of

open SimpleGraph Finset

/-- The Borodin–Kostochka statement, in the form proved in `AllDegrees.lean`. -/
def Statement : Prop :=
  ∀ (k : ℕ), 9 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ k) → G.CliqueFree k → G.Colorable (k - 1)

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No clique has more vertices than the clique number. -/
theorem cliqueFree_of_cliqueNum_lt {k : ℕ} (h : G.cliqueNum < k) : G.CliqueFree k := by
  intro s hs
  have h1 : s.card ≤ G.cliqueNum := hs.isClique.card_le_cliqueNum
  have h2 : s.card = k := hs.card_eq
  omega

/-- A clique has at most Δ + 1 vertices. -/
theorem cliqueNum_le_maxDegree_succ : G.cliqueNum ≤ G.maxDegree + 1 := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rcases Nat.eq_zero_or_pos G.cliqueNum with h0 | hpos
  · omega
  · have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; exact hpos)
    obtain ⟨v, hv⟩ := hne
    have hsub : s.erase v ⊆ G.neighborFinset v := by
      intro w hw
      rw [Finset.mem_erase] at hw
      rw [mem_neighborFinset]
      exact hs.isClique (Finset.mem_coe.2 hv) (Finset.mem_coe.2 hw.2) (Ne.symm hw.1)
    have h1 : (s.erase v).card ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
    have h2 : (s.erase v).card = s.card - 1 := Finset.card_erase_of_mem hv
    have h3 : (G.neighborFinset v).card ≤ G.maxDegree := G.degree_le_maxDegree v
    have h4 : s.card = G.cliqueNum := hs.card_eq
    omega

/-- **Borodin–Kostochka, usual form.** If Δ ≥ 9 then χ ≤ max{ω, Δ − 1}. -/
theorem chromaticNumber_le_max (BK : Statement) (hΔ : 9 ≤ G.maxDegree) :
    G.chromaticNumber ≤ ((max G.cliqueNum (G.maxDegree - 1) : ℕ) : ℕ∞) := by
  have hk : 9 ≤ max G.maxDegree (G.cliqueNum + 1) := le_max_of_le_left hΔ
  have hdeg : ∀ v, G.degree v ≤ max G.maxDegree (G.cliqueNum + 1) :=
    fun v => (G.degree_le_maxDegree v).trans (le_max_left _ _)
  have hfree : G.CliqueFree (max G.maxDegree (G.cliqueNum + 1)) :=
    cliqueFree_of_cliqueNum_lt G (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have col := BK _ hk V G hdeg hfree
  have hle : max G.maxDegree (G.cliqueNum + 1) - 1 ≤ max G.cliqueNum (G.maxDegree - 1) := by
    rcases le_total G.maxDegree (G.cliqueNum + 1) with h | h
    · rw [max_eq_right h]
      exact le_max_of_le_left (by omega)
    · rw [max_eq_left h]
      exact le_max_right _ _
  exact col.chromaticNumber_le.trans (by exact_mod_cast hle)

/-- If χ ≥ Δ ≥ 9 there is a clique on Δ vertices. -/
theorem exists_clique_maxDegree (BK : Statement) (hΔ : 9 ≤ G.maxDegree)
    (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique G.maxDegree s := by
  by_contra h
  have free : G.CliqueFree G.maxDegree := fun s hs => h ⟨s, hs⟩
  have col := BK G.maxDegree hΔ V G (fun v => G.degree_le_maxDegree v) free
  have bound := col.chromaticNumber_le
  have h2 : G.maxDegree ≤ G.maxDegree - 1 := by exact_mod_cast hχ.trans bound
  omega

/-- **Conjecture 1 of Cranston and Rabern for Δ ≥ 9.** If χ ≥ Δ ≥ 9 there is a clique on Δ − 3 vertices. -/
theorem exists_clique_maxDegree_sub_three (BK : Statement) (hΔ : 9 ≤ G.maxDegree)
    (hχ : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber) : ∃ s, G.IsNClique (G.maxDegree - 3) s := by
  obtain ⟨s, hs⟩ := exists_clique_maxDegree G BK hΔ hχ
  have hle : G.maxDegree - 3 ≤ s.card := by rw [hs.card_eq]; omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hle
  exact ⟨t, ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), htc⟩⟩

/-- If χ ≥ Δ = 9 the graph contains a triangle joined to six further vertices. -/
theorem exists_triangle_joined_to_six (BK : Statement) (hΔ : G.maxDegree = 9)
    (hχ : (9 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ T S : Finset V, T.card = 3 ∧ S.card = 6 ∧ Disjoint T S ∧ G.IsClique (T : Set V) ∧
      ∀ t ∈ T, ∀ x ∈ S, G.Adj t x := by
  have hχ' : (G.maxDegree : ℕ∞) ≤ G.chromaticNumber := by rw [hΔ]; exact_mod_cast hχ
  obtain ⟨s, hs⟩ := exists_clique_maxDegree G BK (by omega) hχ'
  have hcard : s.card = 9 := by rw [hs.card_eq, hΔ]
  have h3 : 3 ≤ s.card := by omega
  obtain ⟨T, hTs, hTc⟩ := Finset.exists_subset_card_eq h3
  refine ⟨T, s \ T, hTc, ?_, Finset.disjoint_sdiff, hs.isClique.subset (Finset.coe_subset.mpr hTs), ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hTs
    omega
  · intro t ht x hx
    rw [Finset.mem_sdiff] at hx
    exact hs.isClique (Finset.mem_coe.2 (hTs ht)) (Finset.mem_coe.2 hx.1) (fun h => hx.2 (h ▸ ht))

/-- **Reed's conjecture when ω ≥ Δ − 4 and Δ ≥ 9**: χ ≤ ⌈(ω + Δ + 1)/2⌉. -/
theorem reed_bound (BK : Statement) (hΔ : 9 ≤ G.maxDegree) (hω : G.maxDegree ≤ G.cliqueNum + 4) :
    G.chromaticNumber ≤ (((G.cliqueNum + G.maxDegree + 2) / 2 : ℕ) : ℕ∞) := by
  have h1 := chromaticNumber_le_max G BK hΔ
  have h2 := cliqueNum_le_maxDegree_succ G
  have h3 : max G.cliqueNum (G.maxDegree - 1) ≤ (G.cliqueNum + G.maxDegree + 2) / 2 :=
    max_le (by omega) (by omega)
  exact h1.trans (by exact_mod_cast h3)

end BK9.Of

#print axioms BK9.Of.chromaticNumber_le_max
#print axioms BK9.Of.exists_clique_maxDegree_sub_three
#print axioms BK9.Of.exists_triangle_joined_to_six
#print axioms BK9.Of.reed_bound
