import Mathlib

/-!
# Hall's condition at a clique with few outside neighbours

Self-contained (Mathlib only).  `G` is a finite graph with no 8-colouring, `Q` a set of vertices and
`φ` a colouring of `G - Q` with eight colours.  Then the lists "colours not seen outside `Q`" have no
system of distinct representatives on `Q`, so Hall's condition fails on some `S ⊆ Q`
(`exists_hall_violator`).  When `|Q| = 7` and every vertex of `Q` has at most three neighbours outside
`Q` this leaves two cases (`k7_alternative`): two colours are each seen by all seven vertices, or six
vertices see the same three colours.  When `|Q| = 8` and every vertex has at most two outside
neighbours (`k8_alternative`): one colour is seen by all eight, or seven vertices see the same two.
-/

open Finset

namespace BK9.Attach

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The colours that `q` sees on its neighbours outside `Q`. -/
def seen (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finset V) (φ : V → Fin 8) (q : V) :
    Finset (Fin 8) :=
  (univ.filter fun x => x ∉ Q ∧ G.Adj q x).image φ

theorem mem_seen {Q : Finset V} {φ : V → Fin 8} {q : V} {c : Fin 8} :
    c ∈ seen G Q φ q ↔ ∃ x, x ∉ Q ∧ G.Adj q x ∧ φ x = c := by
  simp only [seen, mem_image, mem_filter, mem_univ, true_and, and_assoc]

theorem card_seen_le {Q : Finset V} {φ : V → Fin 8} {q : V} {k : ℕ}
    (h : (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ k) : (seen G Q φ q).card ≤ k :=
  card_image_le.trans h

/-- **Hall's condition fails.**  If `G` has no 8-colouring and `φ` properly colours `G - Q`, some
`S ⊆ Q` has fewer available colours than vertices. -/
theorem exists_hall_violator (Q : Finset V) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v) (hG : ¬ G.Colorable 8) :
    ∃ S ⊆ Q, (S.biUnion fun q => (seen G Q φ q)ᶜ).card < S.card := by
  by_contra hno
  push Not at hno
  have hall : ∀ s : Finset {q // q ∈ Q},
      s.card ≤ (s.biUnion fun q => (seen G Q φ q.1)ᶜ).card := by
    intro s
    have h1 := hno (s.image Subtype.val) (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := mem_image.mp hx
      exact y.2)
    rw [image_biUnion, card_image_of_injective _ Subtype.val_injective] at h1
    exact h1
  obtain ⟨f, hinj, hf⟩ :=
    (all_card_le_biUnion_card_iff_exists_injective
      (fun q : {q // q ∈ Q} => (seen G Q φ q.1)ᶜ)).mp hall
  refine hG ⟨SimpleGraph.Coloring.mk (fun v => if h : v ∈ Q then f ⟨v, h⟩ else φ v) ?_⟩
  intro u v huv
  by_cases hu : u ∈ Q <;> by_cases hv : v ∈ Q
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    exact G.ne_of_adj huv (congrArg Subtype.val (hinj heq))
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have h1 := hf ⟨u, hu⟩
    rw [mem_compl] at h1
    exact h1 (mem_seen.mpr ⟨v, hv, huv, heq.symm⟩)
  · simp only [hu, hv, ↓reduceDIte]
    intro heq
    have h1 := hf ⟨v, hv⟩
    rw [mem_compl] at h1
    exact h1 (mem_seen.mpr ⟨u, hu, huv.symm, heq⟩)
  · simp only [hu, hv, ↓reduceDIte]
    exact hφ u v hu hv huv

/-- **A seven-set whose vertices have at most three outside neighbours.**  For every 8-colouring of
the rest, two colours are each seen by all seven vertices, or six of them see the same three
colours. -/
theorem k7_alternative (Q : Finset V) (hcard : Q.card = 7)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 3)
    (φ : V → Fin 8) (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v)
    (hG : ¬ G.Colorable 8) :
    (∃ a b : Fin 8, a ≠ b ∧ ∀ q ∈ Q, a ∈ seen G Q φ q ∧ b ∈ seen G Q φ q) ∨
    (∃ S ⊆ Q, S.card = 6 ∧ ∃ C : Finset (Fin 8), C.card = 3 ∧ ∀ q ∈ S, seen G Q φ q = C) := by
  obtain ⟨S, hS, hlt⟩ := exists_hall_violator Q φ hφ hG
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  have hmemc : ∀ c : Fin 8, c ∈ (S.biUnion fun q => (seen G Q φ q)ᶜ)ᶜ ↔
      ∀ q ∈ S, c ∈ seen G Q φ q := by
    intro c
    simp only [mem_compl, mem_biUnion, not_exists, not_and, not_not]
  have hL : ∀ q ∈ S, (seen G Q φ q)ᶜ ⊆ (S.biUnion fun q => (seen G Q φ q)ᶜ) ∧
      5 ≤ ((seen G Q φ q)ᶜ).card := by
    intro q hq
    refine ⟨subset_biUnion_of_mem (fun q => (seen G Q φ q)ᶜ) hq, ?_⟩
    have h3 := card_seen_le (φ := φ) (hout q (hS hq))
    rw [card_compl, Fintype.card_fin]
    omega
  generalize (S.biUnion fun q => (seen G Q φ q)ᶜ) = U at hlt hmemc hL
  have hSle : S.card ≤ 7 := hcard ▸ card_le_card hS
  obtain ⟨q0, hq0⟩ := hSpos
  have hU5 : 5 ≤ U.card := (hL q0 hq0).2.trans (card_le_card (hL q0 hq0).1)
  have hUc : Uᶜ.card = 8 - U.card := by rw [card_compl, Fintype.card_fin]
  by_cases h7 : S.card = 7
  · left
    have hSQ : S = Q := eq_of_subset_of_card_le hS (by omega)
    have h2 : 1 < Uᶜ.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
    refine ⟨a, b, hab, fun q hq => ?_⟩
    have hqS : q ∈ S := by rw [hSQ]; exact hq
    exact ⟨(hmemc a).mp ha q hqS, (hmemc b).mp hb q hqS⟩
  · right
    have h6 : S.card = 6 := by omega
    have hUeq : U.card = 5 := by omega
    refine ⟨S, hS, h6, Uᶜ, by omega, fun q hq => ?_⟩
    have h5 := (hL q hq).2
    have heq := eq_of_subset_of_card_le (hL q hq).1 (by omega)
    rw [← heq, compl_compl]

/-- **An eight-set whose vertices have at most two outside neighbours.**  For every 8-colouring of
the rest, one colour is seen by all eight vertices, or seven of them see the same two colours. -/
theorem k8_alternative (Q : Finset V) (hcard : Q.card = 8)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 2)
    (φ : V → Fin 8) (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v)
    (hG : ¬ G.Colorable 8) :
    (∃ a : Fin 8, ∀ q ∈ Q, a ∈ seen G Q φ q) ∨
    (∃ S ⊆ Q, S.card = 7 ∧ ∃ C : Finset (Fin 8), C.card = 2 ∧ ∀ q ∈ S, seen G Q φ q = C) := by
  obtain ⟨S, hS, hlt⟩ := exists_hall_violator Q φ hφ hG
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  have hmemc : ∀ c : Fin 8, c ∈ (S.biUnion fun q => (seen G Q φ q)ᶜ)ᶜ ↔
      ∀ q ∈ S, c ∈ seen G Q φ q := by
    intro c
    simp only [mem_compl, mem_biUnion, not_exists, not_and, not_not]
  have hL : ∀ q ∈ S, (seen G Q φ q)ᶜ ⊆ (S.biUnion fun q => (seen G Q φ q)ᶜ) ∧
      6 ≤ ((seen G Q φ q)ᶜ).card := by
    intro q hq
    refine ⟨subset_biUnion_of_mem (fun q => (seen G Q φ q)ᶜ) hq, ?_⟩
    have h3 := card_seen_le (φ := φ) (hout q (hS hq))
    rw [card_compl, Fintype.card_fin]
    omega
  generalize (S.biUnion fun q => (seen G Q φ q)ᶜ) = U at hlt hmemc hL
  have hSle : S.card ≤ 8 := hcard ▸ card_le_card hS
  obtain ⟨q0, hq0⟩ := hSpos
  have hU6 : 6 ≤ U.card := (hL q0 hq0).2.trans (card_le_card (hL q0 hq0).1)
  have hUc : Uᶜ.card = 8 - U.card := by rw [card_compl, Fintype.card_fin]
  by_cases h8 : S.card = 8
  · left
    have hSQ : S = Q := eq_of_subset_of_card_le hS (by omega)
    have h2 : 0 < Uᶜ.card := by omega
    obtain ⟨a, ha⟩ := card_pos.mp h2
    refine ⟨a, fun q hq => ?_⟩
    have hqS : q ∈ S := by rw [hSQ]; exact hq
    exact (hmemc a).mp ha q hqS
  · right
    have h7 : S.card = 7 := by omega
    have hUeq : U.card = 6 := by omega
    refine ⟨S, hS, h7, Uᶜ, by omega, fun q hq => ?_⟩
    have h6 := (hL q hq).2
    have heq := eq_of_subset_of_card_le (hL q hq).1 (by omega)
    rw [← heq, compl_compl]

end BK9.Attach
