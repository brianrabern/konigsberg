import Seven.NamedBrooks

/-!
# The named-colours statement for graphs with no 5-clique

`named_of_cliqueFree_five`: let `G` have maximum degree at most 9 and no 5-clique, and let `c` be a
proper partial 8-colouring of vertices of degree at most 8.  Then `G` has a proper 8-colouring that
differs from `c` wherever `c` is defined.

Proof (Lovász's partition, as in Borodin and Kostochka's 1977 bound).  Split the eight colours into two
palettes of four.  Choose a partition of the vertices into two parts minimising the number of edges
inside the parts plus the number of vertices whose forbidden colour lies in the palette of their own
part.  Then every vertex has at most as many neighbours in its part as its list there is long, and each
part is colourable from its lists by Brooks' theorem with named forbidden colours (`named_brooks`),
because a 5-clique is the only obstruction.
-/

open Finset Relation

namespace BK9.NamedBrooks

open GallaiForest K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A set that is not connected has a nonempty proper part with no edge leaving it. -/
theorem split_of_not_conn {B : Finset V} (h : ¬ ConnOn G B) :
    ∃ S ⊆ B, S.Nonempty ∧ (∃ b ∈ B, b ∉ S) ∧ ∀ u ∈ S, ∀ v ∈ B, v ∉ S → ¬ G.Adj u v := by
  classical
  unfold ConnOn at h
  push Not at h
  obtain ⟨u, hu, v, hv, hnr⟩ := h
  refine ⟨B.filter (fun z => Reach G B u z), filter_subset _ _,
    ⟨u, mem_filter.mpr ⟨hu, ReflTransGen.refl⟩⟩, ⟨v, hv, fun h' => hnr (mem_filter.mp h').2⟩, ?_⟩
  intro a ha b hb hbS hab
  exact hbS (mem_filter.mpr ⟨hb, ReflTransGen.tail (mem_filter.mp ha).2 ⟨hab, hb⟩⟩)

/-- List colourings of the two sides of a split combine. -/
theorem listCol_of_split {B S : Finset V} {L : V → Finset ℕ}
    (hcl : ∀ u ∈ S, ∀ v ∈ B, v ∉ S → ¬ G.Adj u v)
    (h1 : ListCol G S L) (h2 : ListCol G (B \ S) L) : ListCol G B L := by
  obtain ⟨f1, hf1L, hf1⟩ := h1
  obtain ⟨f2, hf2L, hf2⟩ := h2
  refine ⟨fun x => if x ∈ S then f1 x else f2 x, ?_, ?_⟩
  · intro x hx
    show (if x ∈ S then f1 x else f2 x) ∈ L x
    by_cases hxS : x ∈ S
    · rw [if_pos hxS]
      exact hf1L x hxS
    · rw [if_neg hxS]
      exact hf2L x (mem_sdiff.mpr ⟨hx, hxS⟩)
  · intro x hx y hy hxy
    show (if x ∈ S then f1 x else f2 x) ≠ (if y ∈ S then f1 y else f2 y)
    by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · rw [if_pos hxS, if_pos hyS]
        exact hf1 x hxS y hyS hxy
      · exact absurd hxy (hcl x hxS y hy hyS)
    · by_cases hyS : y ∈ S
      · exact absurd hxy.symm (hcl y hyS x hx hxS)
      · rw [if_neg hxS, if_neg hyS]
        exact hf2 x (mem_sdiff.mpr ⟨hx, hxS⟩) y (mem_sdiff.mpr ⟨hy, hyS⟩) hxy

/-- Named lists on a set with no clique on `|P| + 1` vertices: colourable.  No connectedness is
assumed. -/
theorem listCol_named {A : Finset V} {P : Finset ℕ} (hP : 3 ≤ P.card) {D : Finset V} {c : V → ℕ}
    {L : V → Finset ℕ}
    (hL1 : ∀ v ∈ A, v ∈ D → L v = P.erase (c v)) (hL2 : ∀ v ∈ A, v ∉ D → L v = P)
    (hproper : ∀ u ∈ A, ∀ v ∈ A, u ∈ D → v ∈ D → G.Adj u v → c u ≠ c v)
    (htight : ∀ v ∈ A, degIn G A v ≤ (L v).card)
    (hK : ∀ K ⊆ A, ¬ G.IsNClique (P.card + 1) K) : ListCol G A L := by
  have key : ∀ B : Finset V, B ⊆ A → ListCol G B L := by
    intro B
    induction B using Finset.strongInduction with
    | H B ih =>
      intro hBA
      by_cases hc : ConnOn G B
      · rcases named_brooks hc hP (fun v hv => hL1 v (hBA hv)) (fun v hv => hL2 v (hBA hv))
          (fun u hu v hv => hproper u (hBA hu) v (hBA hv))
          (fun v hv => (degIn_mono hBA v).trans (htight v (hBA hv))) with h | ⟨hcl, hcard, -⟩
        · exact h
        · exact (hK B hBA ⟨fun a ha b hb hab => hcl a ha b hb hab, hcard⟩).elim
      · obtain ⟨S, hSB, hne, ⟨b, hb, hbS⟩, hcl⟩ := split_of_not_conn hc
        have hss : S ⊂ B :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hSB, fun e => hbS (by rw [e]; exact hb)⟩
        have h1 := ih S hss (hSB.trans hBA)
        have h2 := ih (B \ S) (sdiff_ssubset hSB hne) (sdiff_subset.trans hBA)
        exact listCol_of_split hcl h1 h2
  exact key A Subset.rfl

section Partition

variable [Fintype V]

/-- Twice the number of edges inside `A` and inside its complement, plus twice the weight `a` on `A`
and the weight `b` on the complement. -/
def cost (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V → ℕ) (A : Finset V) : ℕ :=
  e2 G A + e2 G (univ \ A) + 2 * ∑ x ∈ A, a x + 2 * ∑ x ∈ univ \ A, b x

theorem sdiff_erase_univ (A : Finset V) (v : V) : univ \ A.erase v = insert v (univ \ A) := by
  ext x
  rw [mem_sdiff, mem_insert, mem_sdiff, mem_erase]
  constructor
  · rintro ⟨-, h⟩
    by_cases hx : x = v
    · exact Or.inl hx
    · exact Or.inr ⟨mem_univ x, fun hxA => h ⟨hx, hxA⟩⟩
  · rintro (h | ⟨-, h⟩)
    · exact ⟨mem_univ x, fun h' => h'.1 h⟩
    · exact ⟨mem_univ x, fun h' => h h'.2⟩

theorem sdiff_sdiff_univ (A : Finset V) : univ \ (univ \ A) = A := by
  ext x
  rw [mem_sdiff, mem_sdiff]
  constructor
  · rintro ⟨-, h⟩
    by_contra hx
    exact h ⟨mem_univ x, hx⟩
  · intro hx
    exact ⟨mem_univ x, fun h => h.2 hx⟩

/-- Moving `v` out of `A`. -/
theorem cost_move (a b : V → ℕ) {A : Finset V} {v : V} (hv : v ∈ A) :
    cost G a b (A.erase v) + 2 * (degIn G A v + a v) =
      cost G a b A + 2 * (degIn G (univ \ A) v + b v) := by
  have h1 := e2_erase (G := G) hv
  have hv' : v ∉ univ \ A := fun h => (mem_sdiff.mp h).2 hv
  have h2 := e2_insert (G := G) hv'
  have h3 := add_sum_erase A a hv
  have h4 := sum_insert (f := b) hv'
  unfold cost
  rw [sdiff_erase_univ]
  omega

theorem cost_symm (a b : V → ℕ) (A : Finset V) : cost G a b (univ \ A) = cost G b a A := by
  unfold cost
  rw [sdiff_sdiff_univ]
  omega

/-- At a minimum of the cost, a vertex has no more neighbours (weighted) in its own part than in the
other. -/
theorem opt_le (a b : V → ℕ) {A : Finset V} (hmin : ∀ X : Finset V, cost G a b A ≤ cost G a b X)
    {v : V} (hv : v ∈ A) : degIn G A v + a v ≤ degIn G (univ \ A) v + b v := by
  have h1 := cost_move (G := G) a b hv
  have h2 := hmin (A.erase v)
  omega

theorem degIn_add_compl (A : Finset V) (v : V) :
    degIn G A v + degIn G (univ \ A) v = G.degree v := by
  have h := degIn_union (G := G) (disjoint_sdiff (s := A) (t := univ)) v
  rw [union_sdiff_of_subset (subset_univ A), degIn_univ] at h
  omega

end Partition

/-- The list of `v` in the palette `P`: `P`, minus the forbidden colour if `v` is in `D`. -/
def listOf (P : Finset ℕ) (D : Finset V) (c : V → Fin 8) (v : V) : Finset ℕ :=
  if v ∈ D then P.erase (c v).val else P

theorem listOf_pos {P : Finset ℕ} {D : Finset V} {c : V → Fin 8} {v : V} (hv : v ∈ D) :
    listOf P D c v = P.erase (c v).val := if_pos hv

theorem listOf_neg {P : Finset ℕ} {D : Finset V} {c : V → Fin 8} {v : V} (hv : v ∉ D) :
    listOf P D c v = P := if_neg hv

theorem listOf_subset (P : Finset ℕ) (D : Finset V) (c : V → Fin 8) (v : V) :
    listOf P D c v ⊆ P := by
  intro a ha
  by_cases hv : v ∈ D
  · rw [listOf_pos hv] at ha
    exact (mem_erase.mp ha).2
  · rw [listOf_neg hv] at ha
    exact ha

/-- A vertex lacks at most one colour in the two palettes together, and none if it has no forbidden
colour. -/
theorem lack_le [Fintype V] (hdeg : ∀ v, G.degree v ≤ 9) {D : Finset V}
    (hlow : ∀ v ∈ D, G.degree v ≤ 8) (c : V → Fin 8) (v : V) :
    G.degree v + (4 - (listOf (range 4) D c v).card) + (4 - (listOf (Ico 4 8) D c v).card) ≤ 9 := by
  by_cases hv : v ∈ D
  · rw [listOf_pos hv, listOf_pos hv]
    have h8 := hlow v hv
    by_cases hk : (c v).val < 4
    · have h1 : (c v).val ∉ Ico 4 8 := fun h => by
        have := (mem_Ico.mp h).1
        omega
      rw [erase_eq_of_notMem h1]
      have h2 := pred_card_le_card_erase (s := range 4) (a := (c v).val)
      rw [card_range] at h2
      rw [Nat.card_Ico]
      omega
    · have h1 : (c v).val ∉ range 4 := fun h => hk (mem_range.mp h)
      rw [erase_eq_of_notMem h1]
      have h2 := pred_card_le_card_erase (s := Ico 4 8) (a := (c v).val)
      rw [Nat.card_Ico] at h2
      rw [card_range]
      omega
  · rw [listOf_neg hv, listOf_neg hv, card_range, Nat.card_Ico]
    have := hdeg v
    omega

/-- **The named-colours statement holds for graphs with no 5-clique.** -/
theorem named_of_cliqueFree_five [Fintype V] (hdeg : ∀ v, G.degree v ≤ 9) (hfree : G.CliqueFree 5)
    (D : Finset V) (c : V → Fin 8) (hlow : ∀ v ∈ D, G.degree v ≤ 8)
    (hc : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v) :
    ∃ φ : V → Fin 8, (∀ u v, G.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v := by
  obtain ⟨a, ha⟩ : ∃ a : V → ℕ, ∀ v, a v = 4 - (listOf (range 4) D c v).card :=
    ⟨fun v => 4 - (listOf (range 4) D c v).card, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : V → ℕ, ∀ v, b v = 4 - (listOf (Ico 4 8) D c v).card :=
    ⟨fun v => 4 - (listOf (Ico 4 8) D c v).card, fun _ => rfl⟩
  obtain ⟨A, -, hmin⟩ := exists_min_image (univ : Finset (Finset V)) (cost G a b) ⟨∅, mem_univ _⟩
  have hmin' : ∀ X : Finset V, cost G a b A ≤ cost G a b X := fun X => hmin X (mem_univ X)
  have hmin'' : ∀ X : Finset V, cost G b a (univ \ A) ≤ cost G b a X := by
    intro X
    rw [cost_symm b a A, ← cost_symm a b X]
    exact hmin' (univ \ X)
  have hsum : ∀ v, G.degree v + a v + b v ≤ 9 := by
    intro v
    rw [ha v, hb v]
    exact lack_le hdeg hlow c v
  have hA : ∀ v ∈ A, degIn G A v ≤ (listOf (range 4) D c v).card := by
    intro v hv
    have h1 := opt_le (G := G) a b hmin' hv
    have h2 := degIn_add_compl (G := G) A v
    have h3 := hsum v
    have h4 := card_le_card (listOf_subset (range 4) D c v)
    rw [card_range] at h4
    rw [ha v] at h1 h3
    omega
  have hR : ∀ v ∈ univ \ A, degIn G (univ \ A) v ≤ (listOf (Ico 4 8) D c v).card := by
    intro v hv
    have h1 := opt_le (G := G) b a hmin'' hv
    rw [sdiff_sdiff_univ] at h1
    have h2 := degIn_add_compl (G := G) A v
    have h3 := hsum v
    have h4 := card_le_card (listOf_subset (Ico 4 8) D c v)
    rw [Nat.card_Ico] at h4
    rw [hb v] at h1 h3
    omega
  have h5a : (range 4).card + 1 = 5 := by simp
  have h5b : (Ico 4 8).card + 1 = 5 := by simp
  have hcolA : ListCol G A (listOf (range 4) D c) :=
    listCol_named (P := range 4) (D := D) (c := fun v => (c v).val) (by simp)
      (fun v _ hv => listOf_pos hv) (fun v _ hv => listOf_neg hv)
      (fun u _ v _ hu hv huv h => hc u hu v hv huv (Fin.ext h)) hA
      (fun K _ hK => hfree K (by rw [h5a] at hK; exact hK))
  have hcolR : ListCol G (univ \ A) (listOf (Ico 4 8) D c) :=
    listCol_named (P := Ico 4 8) (D := D) (c := fun v => (c v).val) (by simp)
      (fun v _ hv => listOf_pos hv) (fun v _ hv => listOf_neg hv)
      (fun u _ v _ hu hv huv h => hc u hu v hv huv (Fin.ext h)) hR
      (fun K _ hK => hfree K (by rw [h5b] at hK; exact hK))
  obtain ⟨fA, hfAL, hfA⟩ := hcolA
  obtain ⟨fR, hfRL, hfR⟩ := hcolR
  obtain ⟨g, hgA, hgR⟩ : ∃ g : V → ℕ, (∀ v ∈ A, g v = fA v) ∧ (∀ v, v ∉ A → g v = fR v) :=
    ⟨fun v => if v ∈ A then fA v else fR v, fun v hv => if_pos hv, fun v hv => if_neg hv⟩
  have hlt4 : ∀ v ∈ A, g v < 4 := by
    intro v hv
    rw [hgA v hv]
    exact mem_range.mp (listOf_subset _ D c v (hfAL v hv))
  have hge4 : ∀ v, v ∉ A → 4 ≤ g v ∧ g v < 8 := by
    intro v hv
    rw [hgR v hv]
    exact mem_Ico.mp (listOf_subset _ D c v (hfRL v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)))
  have hg8 : ∀ v, g v < 8 := by
    intro v
    by_cases hv : v ∈ A
    · have := hlt4 v hv
      omega
    · exact (hge4 v hv).2
  refine ⟨fun v => ⟨g v, hg8 v⟩, ?_, ?_⟩
  · intro u v huv h
    have h' : g u = g v := congrArg Fin.val h
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · rw [hgA u hu, hgA v hv] at h'
        exact hfA u hu v hv huv h'
      · have h6 := hlt4 u hu
        have h7 := (hge4 v hv).1
        omega
    · by_cases hv : v ∈ A
      · have h6 := hlt4 v hv
        have h7 := (hge4 u hu).1
        omega
      · rw [hgR u hu, hgR v hv] at h'
        exact hfR u (mem_sdiff.mpr ⟨mem_univ u, hu⟩) v (mem_sdiff.mpr ⟨mem_univ v, hv⟩) huv h'
  · intro v hvD h
    have h' : g v = (c v).val := congrArg Fin.val h
    by_cases hv : v ∈ A
    · have h1 := hfAL v hv
      rw [listOf_pos hvD] at h1
      rw [hgA v hv] at h'
      exact (mem_erase.mp h1).1 h'
    · have h1 := hfRL v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)
      rw [listOf_pos hvD] at h1
      rw [hgR v hv] at h'
      exact (mem_erase.mp h1).1 h'

end BK9.NamedBrooks
