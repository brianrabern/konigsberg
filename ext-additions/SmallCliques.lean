import Mathlib

/-!
# Graphs of degrees four and five whose high vertices form cliques of size at most two

`four_colourable`: let `S` be a finite set of vertices of a graph in which every vertex of `S` has four or
five neighbours in `S` (*lows* and *highs*), every high has at most one high neighbour, `S` contains no
5-clique, and there are at most two more lows than highs.  Then `S` is 4-colourable.

With the density theorem of Kostochka and Yancey (a 5-critical graph that is not 5-Ore has
`9|V| - 4|E| ≤ 2`, which for degrees four and five is `lows - highs ≤ 2`) this gives: a 5-critical graph
of maximum degree 5 whose highs induce components with at most two vertices is 5-Ore.

Proof.  Counting the edges between lows and highs shows that the lows carry at most four edges
(`low_edge_bound`).  If the lows contain no triangle they are 2-colourable (`core_c4`, `peel`), and the
highs take the other two colours.  Otherwise the lows are a triangle `u v w` plus at most one edge
(`classification`), and one of three explicit colourings works (`recipe_one`, `recipe_two`,
`recipe_three`), all instances of `general_recipe`.
-/

namespace BK9.SmallCliques

open Finset

/-! ## Counting distinct members -/

section Card

variable {α : Type*} [DecidableEq α]

theorem card_two (s : Finset α) {a b : α} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    2 ≤ s.card := by
  have h1 := card_erase_of_mem ha
  have h2 : 0 < (s.erase a).card :=
    card_pos.mpr ⟨b, mem_erase.mpr ⟨fun h => hab h.symm, hb⟩⟩
  omega

theorem card_three (s : Finset α) {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have h1 := card_erase_of_mem ha
  have h2 := card_two (s.erase a) (mem_erase.mpr ⟨fun h => hab h.symm, hb⟩)
    (mem_erase.mpr ⟨fun h => hac h.symm, hc⟩) hbc
  omega

theorem card_four (s : Finset α) {a b c d : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : 4 ≤ s.card := by
  have h1 := card_erase_of_mem ha
  have h2 := card_three (s.erase a) (mem_erase.mpr ⟨fun h => hab h.symm, hb⟩)
    (mem_erase.mpr ⟨fun h => hac h.symm, hc⟩) (mem_erase.mpr ⟨fun h => had h.symm, hd⟩)
    hbc hbd hcd
  omega

theorem card_five (s : Finset α) {a b c d e : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (he : e ∈ s) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    5 ≤ s.card := by
  have h1 := card_erase_of_mem ha
  have h2 := card_four (s.erase a) (mem_erase.mpr ⟨fun h => hab h.symm, hb⟩)
    (mem_erase.mpr ⟨fun h => hac h.symm, hc⟩) (mem_erase.mpr ⟨fun h => had h.symm, hd⟩)
    (mem_erase.mpr ⟨fun h => hae h.symm, he⟩) hbc hbd hbe hcd hce hde
  omega

theorem card_six (s : Finset α) {a b c d e f : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (he : e ∈ s) (hf : f ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    6 ≤ s.card := by
  have h1 := card_erase_of_mem ha
  have h2 := card_five (s.erase a) (mem_erase.mpr ⟨fun h => hab h.symm, hb⟩)
    (mem_erase.mpr ⟨fun h => hac h.symm, hc⟩) (mem_erase.mpr ⟨fun h => had h.symm, hd⟩)
    (mem_erase.mpr ⟨fun h => hae h.symm, he⟩) (mem_erase.mpr ⟨fun h => haf h.symm, hf⟩)
    hbc hbd hbe hbf hcd hce hcf hde hdf hef
  omega

/-- A set splits into the members with a property and those without. -/
theorem card_split (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card ≤ s.card := by
  have hd : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have e := card_union_of_disjoint hd
  have le := card_le_card (union_subset (filter_subset p s) (filter_subset (fun x => ¬ p x) s))
  omega

/-- Six members with a property and three without need nine elements. -/
theorem three_outside (D : Finset α) (P : α → Prop) [DecidablePred P]
    (h6 : 6 ≤ (D.filter P).card) (hD : D.card ≤ 8) {e1 e2 e3 : α}
    (m1 : e1 ∈ D) (m2 : e2 ∈ D) (m3 : e3 ∈ D) (n1 : ¬ P e1) (n2 : ¬ P e2) (n3 : ¬ P e3)
    (d12 : e1 ≠ e2) (d13 : e1 ≠ e3) (d23 : e2 ≠ e3) : False := by
  have hs := card_split D P
  have h3 := card_three (D.filter (fun x => ¬ P x)) (mem_filter.mpr ⟨m1, n1⟩)
    (mem_filter.mpr ⟨m2, n2⟩) (mem_filter.mpr ⟨m3, n3⟩) d12 d13 d23
  omega

theorem mem_three {u v w z : α} : z ∈ ({u, v, w} : Finset α) ↔ z = u ∨ z = v ∨ z = w := by
  simp

theorem mem_five {u v w x x' z : α} :
    z ∈ ({u, v, w, x, x'} : Finset α) ↔ z = u ∨ z = v ∨ z = w ∨ z = x ∨ z = x' := by
  simp

end Card

/-! ## Colour functions -/

theorem bnot_ne (b : Bool) : (!b) ≠ b := by cases b <;> decide

theorem ne_bnot (b : Bool) : b ≠ (!b) := by cases b <;> decide

section Colours

variable {V : Type*}

/-- Colour of an ordinary high: 0 or 1. -/
def hcol (ψ : V → Bool) (x : V) : ℕ := if ψ x = true then 0 else 1

theorem hcol_lt (ψ : V → Bool) (x : V) : hcol ψ x < 2 := by
  unfold hcol
  split_ifs <;> omega

theorem hcol_true {ψ : V → Bool} {x : V} (h : ψ x = true) : hcol ψ x = 0 := by
  unfold hcol
  rw [if_pos h]

theorem hcol_ne {ψ : V → Bool} {x y : V} (h : ψ x ≠ ψ y) : hcol ψ x ≠ hcol ψ y := by
  unfold hcol
  cases hx : ψ x <;> cases hy : ψ y
  · exact absurd (hx.trans hy.symm) h
  · decide
  · decide
  · exact absurd (hx.trans hy.symm) h

open Classical in
/-- Colour of a high: 2 if it is special, otherwise its ordinary colour. -/
noncomputable def hcG (Sp : V → Prop) (ψ : V → Bool) (y : V) : ℕ :=
  if Sp y then 2 else hcol ψ y

theorem hcG_sp {Sp : V → Prop} {ψ : V → Bool} {y : V} (h : Sp y) : hcG Sp ψ y = 2 := by
  unfold hcG
  rw [if_pos h]

theorem hcG_nsp {Sp : V → Prop} {ψ : V → Bool} {y : V} (h : ¬ Sp y) :
    hcG Sp ψ y = hcol ψ y := by
  unfold hcG
  rw [if_neg h]

theorem hcG_lt2 {Sp : V → Prop} {ψ : V → Bool} {y : V} (h : ¬ Sp y) : hcG Sp ψ y < 2 := by
  have e := hcG_nsp (ψ := ψ) h
  have l := hcol_lt ψ y
  omega

theorem hcG_true {Sp : V → Prop} {ψ : V → Bool} {y : V} (h : ¬ Sp y) (h' : ψ y = true) :
    hcG Sp ψ y = 0 := by
  have e := hcG_nsp (ψ := ψ) h
  have l := hcol_true h'
  omega

theorem hcG_le (Sp : V → Prop) (ψ : V → Bool) (y : V) : hcG Sp ψ y ≤ 2 := by
  by_cases h : Sp y
  · have e := hcG_sp (ψ := ψ) h
    omega
  · have e := hcG_lt2 (ψ := ψ) h
    omega

variable [DecidableEq V]

/-- Colour of a low: 1 on `A`, 2 on `B`, 3 elsewhere. -/
def lcF (A B : Finset V) (z : V) : ℕ := if z ∈ A then 1 else if z ∈ B then 2 else 3

theorem lcF_one {A B : Finset V} {z : V} (h : z ∈ A) : lcF A B z = 1 := by
  unfold lcF
  rw [if_pos h]

theorem lcF_two {A B : Finset V} {z : V} (h1 : z ∉ A) (h2 : z ∈ B) : lcF A B z = 2 := by
  unfold lcF
  rw [if_neg h1, if_pos h2]

theorem lcF_three {A B : Finset V} {z : V} (h1 : z ∉ A) (h2 : z ∉ B) : lcF A B z = 3 := by
  unfold lcF
  rw [if_neg h1, if_neg h2]

theorem lcF_lt (A B : Finset V) (z : V) : lcF A B z < 4 := by
  unfold lcF
  split_ifs <;> omega

theorem lcF_ge_two {A B : Finset V} {z : V} (h : z ∉ A) : 2 ≤ lcF A B z := by
  by_cases hB : z ∈ B
  · have e := lcF_two h hB
    omega
  · have e := lcF_three h hB
    omega

end Colours

/-! ## Two-colouring by peeling -/

section Main

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A set is 2-colourable if every subset in which each vertex has two neighbours is. -/
theorem peel (S : Finset V)
    (hcore : ∀ A : Finset V, A ⊆ S →
      (∀ v ∈ A, ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ G.Adj v y ∧ G.Adj v y') →
      ∃ g : V → Bool, ∀ y ∈ A, ∀ y' ∈ A, G.Adj y y' → g y ≠ g y') :
    ∃ g : V → Bool, ∀ y ∈ S, ∀ y' ∈ S, G.Adj y y' → g y ≠ g y' := by
  classical
  have key : ∀ n : ℕ, ∀ A : Finset V, A.card = n → A ⊆ S →
      ∃ g : V → Bool, ∀ y ∈ A, ∀ y' ∈ A, G.Adj y y' → g y ≠ g y' := by
    intro n
    induction n with
    | zero =>
      intro A hA _
      have hA0 : A = ∅ := card_eq_zero.mp hA
      refine ⟨fun _ => true, ?_⟩
      intro y hy
      rw [hA0] at hy
      exact absurd hy (notMem_empty y)
    | succ n ih =>
      intro A hA hsub
      by_cases hlow : ∃ v ∈ A, ∀ y ∈ A, ∀ y' ∈ A, G.Adj v y → G.Adj v y' → y = y'
      · obtain ⟨v, hv, huniq⟩ := hlow
        have hc : (A.erase v).card = n := by
          rw [card_erase_of_mem hv]
          omega
        obtain ⟨g, hg⟩ := ih (A.erase v) hc ((erase_subset v A).trans hsub)
        by_cases hex : ∃ y ∈ A, G.Adj v y
        · obtain ⟨y0, hy0, hadj0⟩ := hex
          refine ⟨Function.update g v (!g y0), ?_⟩
          intro y hy y' hy' hadj
          by_cases h1 : y = v
          · by_cases h2 : y' = v
            · exact absurd (h1.trans h2.symm) (G.ne_of_adj hadj)
            · rw [h1] at hadj
              have e : y0 = y' := huniq y0 hy0 y' hy' hadj0 hadj
              rw [h1, Function.update_self, Function.update_of_ne h2, ← e]
              exact bnot_ne _
          · by_cases h2 : y' = v
            · rw [h2] at hadj
              have e : y0 = y := huniq y0 hy0 y hy hadj0 hadj.symm
              rw [h2, Function.update_of_ne h1, Function.update_self, ← e]
              exact ne_bnot _
            · rw [Function.update_of_ne h1, Function.update_of_ne h2]
              exact hg y (mem_erase.mpr ⟨h1, hy⟩) y' (mem_erase.mpr ⟨h2, hy'⟩) hadj
        · refine ⟨g, ?_⟩
          intro y hy y' hy' hadj
          by_cases h1 : y = v
          · rw [h1] at hadj
            exact absurd ⟨y', hy', hadj⟩ hex
          · by_cases h2 : y' = v
            · rw [h2] at hadj
              exact absurd ⟨y, hy, hadj.symm⟩ hex
            · exact hg y (mem_erase.mpr ⟨h1, hy⟩) y' (mem_erase.mpr ⟨h2, hy'⟩) hadj
      · have hmin : ∀ v ∈ A, ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ G.Adj v y ∧ G.Adj v y' := by
          intro v hv
          by_contra hno
          apply hlow
          refine ⟨v, hv, ?_⟩
          intro y hy y' hy' h1 h2
          by_contra hne
          exact hno ⟨y, hy, y', hy', hne, h1, h2⟩
        exact hcore A hsub hmin
  exact key S.card S rfl (Subset.refl S)

open Classical in
/-- A 2-colouring of the highs with a prescribed set coloured `true`. -/
noncomputable def presc (H : Finset V) (P : V → Prop) (ψ0 : V → Bool) (z : V) : Bool :=
  if P z then true else if (∃ y ∈ H, P y ∧ G.Adj z y) then false else ψ0 z

theorem presc_pos {H : Finset V} {P : V → Prop} {ψ0 : V → Bool} {z : V} (h : P z) :
    presc G H P ψ0 z = true := by
  unfold presc
  rw [if_pos h]

theorem presc_nbr {H : Finset V} {P : V → Prop} {ψ0 : V → Bool} {z : V} (h : ¬ P z)
    (h' : ∃ y ∈ H, P y ∧ G.Adj z y) : presc G H P ψ0 z = false := by
  unfold presc
  rw [if_neg h, if_pos h']

theorem presc_base {H : Finset V} {P : V → Prop} {ψ0 : V → Bool} {z : V} (h : ¬ P z)
    (h' : ¬ ∃ y ∈ H, P y ∧ G.Adj z y) : presc G H P ψ0 z = ψ0 z := by
  unfold presc
  rw [if_neg h, if_neg h']

/-- If every high has at most one high neighbour, the highs have a proper 2-colouring in which a
given independent set is coloured `true`. -/
theorem high_colouring (H : Finset V)
    (hpair : ∀ x ∈ H, ∀ y ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x y' → y = y')
    (P : V → Prop) (hP : ∀ y ∈ H, ∀ y' ∈ H, P y → P y' → ¬ G.Adj y y') :
    ∃ ψ : V → Bool, (∀ y ∈ H, ∀ y' ∈ H, G.Adj y y' → ψ y ≠ ψ y') ∧
      ∀ y ∈ H, P y → ψ y = true := by
  have hcore : ∀ A : Finset V, A ⊆ H →
      (∀ v ∈ A, ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ G.Adj v y ∧ G.Adj v y') →
      ∃ g : V → Bool, ∀ y ∈ A, ∀ y' ∈ A, G.Adj y y' → g y ≠ g y' := by
    intro A hA hmin
    refine ⟨fun _ => true, ?_⟩
    intro y hy
    obtain ⟨z, hz, z', hz', hne, h1, h2⟩ := hmin y hy
    exact absurd (hpair y (hA hy) z (hA hz) z' (hA hz') h1 h2) hne
  obtain ⟨ψ0, h0⟩ := peel G H hcore
  refine ⟨presc G H P ψ0, ?_, ?_⟩
  · intro y hy y' hy' hadj
    by_cases hPy : P y
    · have hPy' : ¬ P y' := fun h => hP y hy y' hy' hPy h hadj
      rw [presc_pos G hPy, presc_nbr G hPy' ⟨y, hy, hPy, hadj.symm⟩]
      decide
    · by_cases hPy' : P y'
      · rw [presc_nbr G hPy ⟨y', hy', hPy', hadj⟩, presc_pos G hPy']
        decide
      · have h1 : ¬ ∃ t ∈ H, P t ∧ G.Adj y t := by
          rintro ⟨t, ht, hPt, hadjt⟩
          have e : y' = t := hpair y hy y' hy' t ht hadj hadjt
          rw [e] at hPy'
          exact hPy' hPt
        have h2 : ¬ ∃ t ∈ H, P t ∧ G.Adj y' t := by
          rintro ⟨t, ht, hPt, hadjt⟩
          have e : y = t := hpair y' hy' y hy t ht hadj.symm hadjt
          rw [e] at hPy
          exact hPy hPt
        rw [presc_base G hPy h1, presc_base G hPy' h2]
        exact h0 y hy y' hy' hadj
  · intro y _ hPy
    exact presc_pos G hPy

/-! ## The setting -/

variable {L H : Finset V}

/-- Lows `L` and highs `H`: what the main argument uses. -/
structure Ctx (G : SimpleGraph V) [DecidableRel G.Adj] (L H : Finset V) : Prop where
  disj : ∀ v ∈ L, v ∉ H
  pair : ∀ x ∈ H, ∀ y ∈ H, ∀ y' ∈ H, G.Adj x y → G.Adj x y' → y = y'
  deg : ∀ z ∈ L, (L.filter (G.Adj z)).card + (H.filter (G.Adj z)).card = 4
  sum : ∑ z ∈ L, (L.filter (G.Adj z)).card ≤ 8
  noK5 : ∀ T : Finset V, T ⊆ L ∪ H → T.card = 5 → ¬ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b

/-- The conclusion: a proper colouring of `L ∪ H` with four colours. -/
def Good (G : SimpleGraph V) (L H : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ L ∪ H, c v < 4) ∧ ∀ y ∈ L ∪ H, ∀ z ∈ L ∪ H, G.Adj y z → c y ≠ c z

/-- The general colouring: lows in `A` get 1, lows in `B` get 2, the other lows 3; special highs get 2,
the other highs 0 or 1, with 0 on a prescribed independent set. -/
theorem general_recipe (ctx : Ctx G L H) (A B : Finset V) (Sp P : V → Prop)
    (g0 : ∀ y ∈ H, ∀ y' ∈ H, Sp y → Sp y' → ¬ G.Adj y y')
    (g4 : ∀ y ∈ H, ∀ y' ∈ H, P y → P y' → ¬ G.Adj y y')
    (g1 : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → lcF A B y ≠ lcF A B z)
    (g2 : ∀ z ∈ L, z ∈ A → ∀ y ∈ H, G.Adj z y → Sp y ∨ P y)
    (g3 : ∀ z ∈ L, z ∉ A → z ∈ B → ∀ y ∈ H, G.Adj z y → ¬ Sp y) : Good G L H := by
  obtain ⟨ψ, hψ1, hψ2⟩ := high_colouring G H ctx.pair P g4
  have lh : ∀ z ∈ L, ∀ y ∈ H, G.Adj z y → lcF A B z ≠ hcG Sp ψ y := by
    intro z hz y hy hadj
    by_cases hA : z ∈ A
    · have e1 := lcF_one (B := B) hA
      by_cases hs : Sp y
      · have e2 := hcG_sp (ψ := ψ) hs
        omega
      · have hPy : P y := (g2 z hz hA y hy hadj).resolve_left hs
        have e2 := hcG_true hs (hψ2 y hy hPy)
        omega
    · by_cases hB : z ∈ B
      · have e1 := lcF_two hA hB
        have hs : ¬ Sp y := g3 z hz hA hB y hy hadj
        have e2 := hcG_lt2 (ψ := ψ) hs
        omega
      · have e1 := lcF_three hA hB
        have e2 := hcG_le Sp ψ y
        omega
  have hh : ∀ y ∈ H, ∀ y' ∈ H, G.Adj y y' → hcG Sp ψ y ≠ hcG Sp ψ y' := by
    intro y hy y' hy' hadj
    by_cases hs : Sp y
    · have hs' : ¬ Sp y' := fun h => g0 y hy y' hy' hs h hadj
      have e1 := hcG_sp (ψ := ψ) hs
      have e2 := hcG_lt2 (ψ := ψ) hs'
      omega
    · by_cases hs' : Sp y'
      · have e1 := hcG_lt2 (ψ := ψ) hs
        have e2 := hcG_sp (ψ := ψ) hs'
        omega
      · rw [hcG_nsp hs, hcG_nsp hs']
        exact hcol_ne (hψ1 y hy y' hy' hadj)
  unfold Good
  refine ⟨fun z => if z ∈ L then lcF A B z else hcG Sp ψ z, ?_, ?_⟩
  · intro z _
    show (if z ∈ L then lcF A B z else hcG Sp ψ z) < 4
    by_cases h : z ∈ L
    · rw [if_pos h]
      exact lcF_lt A B z
    · rw [if_neg h]
      have e := hcG_le Sp ψ z
      omega
  · intro y hy z hz hadj
    show (if y ∈ L then lcF A B y else hcG Sp ψ y) ≠ (if z ∈ L then lcF A B z else hcG Sp ψ z)
    by_cases h1 : y ∈ L
    · by_cases h2 : z ∈ L
      · rw [if_pos h1, if_pos h2]
        exact g1 y h1 z h2 hadj
      · have hzH : z ∈ H := (mem_union.mp hz).resolve_left h2
        rw [if_pos h1, if_neg h2]
        exact lh y h1 z hzH hadj
    · have hyH : y ∈ H := (mem_union.mp hy).resolve_left h1
      by_cases h2 : z ∈ L
      · rw [if_neg h1, if_pos h2]
        exact (lh z h2 y hyH hadj.symm).symm
      · have hzH : z ∈ H := (mem_union.mp hz).resolve_left h2
        rw [if_neg h1, if_neg h2]
        exact hh y hyH z hzH hadj

/-- A low with two low neighbours has at most two high neighbours. -/
theorem high_nbrs_two (ctx : Ctx G L H) {u v w y1 y2 y3 : V} (hu : u ∈ L) (hv : v ∈ L)
    (hw : w ∈ L) (hvw : v ≠ w) (auv : G.Adj u v) (auw : G.Adj u w)
    (h1 : y1 ∈ H) (h2 : y2 ∈ H) (h3 : y3 ∈ H) (a1 : G.Adj u y1) (a2 : G.Adj u y2)
    (a3 : G.Adj u y3) (d12 : y1 ≠ y2) (d13 : y1 ≠ y3) (d23 : y2 ≠ y3) : False := by
  have hl := card_two (L.filter (G.Adj u)) (mem_filter.mpr ⟨hv, auv⟩)
    (mem_filter.mpr ⟨hw, auw⟩) hvw
  have hh := card_three (H.filter (G.Adj u)) (mem_filter.mpr ⟨h1, a1⟩)
    (mem_filter.mpr ⟨h2, a2⟩) (mem_filter.mpr ⟨h3, a3⟩) d12 d13 d23
  have hd := ctx.deg u hu
  omega

/-- A low with three low neighbours has pairwise non-adjacent high neighbours (at most one). -/
theorem indep_of_three_low (ctx : Ctx G L H) {t p q r : V} (ht : t ∈ L) (hp : p ∈ L)
    (hq : q ∈ L) (hr : r ∈ L) (dpq : p ≠ q) (dpr : p ≠ r) (dqr : q ≠ r)
    (atp : G.Adj t p) (atq : G.Adj t q) (atr : G.Adj t r) :
    ∀ y ∈ H, ∀ y' ∈ H, G.Adj t y → G.Adj t y' → ¬ G.Adj y y' := by
  intro y hy y' hy' a1 a2 a3
  have h3 := card_three (L.filter (G.Adj t)) (mem_filter.mpr ⟨hp, atp⟩)
    (mem_filter.mpr ⟨hq, atq⟩) (mem_filter.mpr ⟨hr, atr⟩) dpq dpr dqr
  have h2 := card_two (H.filter (G.Adj t)) (mem_filter.mpr ⟨hy, a1⟩)
    (mem_filter.mpr ⟨hy', a2⟩) (G.ne_of_adj a3)
  have hd := ctx.deg t ht
  omega

/-! ## The colourings of the lows -/

/-- Lows: `u` gets 1, `w` and the set `X` get 2, the rest 3.  Proper when every low edge lies in the
triangle `T`, or meets `u`, or lies outside `T` with exactly one end in `X`. -/
theorem ll_shape (T X : Finset V) {u v w : V} (huT : u ∈ T) (hvT : v ∈ T) (hwT : w ∈ T)
    (hTel : ∀ z ∈ T, z = u ∨ z = v ∨ z = w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hXT : ∀ z ∈ X, z ∉ T)
    (hX : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → (y ∈ T ∧ z ∈ T) ∨ (y = u ∨ z = u) ∨
      (y ∉ T ∧ z ∉ T ∧ ((y ∈ X ∧ z ∉ X) ∨ (y ∉ X ∧ z ∈ X)))) :
    ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → lcF {u} (insert w X) y ≠ lcF {u} (insert w X) z := by
  have eu : lcF {u} (insert w X) u = 1 := lcF_one (mem_singleton.mpr rfl)
  have ew : lcF {u} (insert w X) w = 2 :=
    lcF_two (fun h => huw (mem_singleton.mp h).symm) (mem_insert_self w X)
  have ev : lcF {u} (insert w X) v = 3 :=
    lcF_three (fun h => huv (mem_singleton.mp h).symm) (fun h => by
      rcases mem_insert.mp h with h | h
      · exact hvw h
      · exact hXT v h hvT)
  have out : ∀ y, y ∉ T → (y ∈ X → lcF {u} (insert w X) y = 2) ∧
      (y ∉ X → lcF {u} (insert w X) y = 3) := by
    intro y hy
    have h1 : y ∉ ({u} : Finset V) := fun h => hy (by
      rw [mem_singleton.mp h]
      exact huT)
    constructor
    · intro h
      exact lcF_two h1 (mem_insert_of_mem h)
    · intro h
      exact lcF_three h1 (fun h' => by
        rcases mem_insert.mp h' with h' | h'
        · exact hy (by
            rw [h']
            exact hwT)
        · exact h h')
  intro y hy z hz hadj
  have hne := G.ne_of_adj hadj
  rcases hX y hy z hz hadj with ⟨hTy, hTz⟩ | hmid | ⟨hTy, hTz, hxor⟩
  · rcases hTel y hTy with e1 | e1 | e1 <;> rcases hTel z hTz with e2 | e2 | e2 <;>
      rw [e1, e2] <;> first | exact absurd (e1.trans e2.symm) hne | omega
  · rcases hmid with e | e
    · have hz' : z ∉ ({u} : Finset V) := fun h => hne (e.trans (mem_singleton.mp h).symm)
      have l := lcF_ge_two (B := insert w X) hz'
      rw [e]
      omega
    · have hy' : y ∉ ({u} : Finset V) := fun h => hne ((mem_singleton.mp h).trans e.symm)
      have l := lcF_ge_two (B := insert w X) hy'
      rw [e]
      omega
  · rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := (out y hTy).1 h1
      have e2 := (out z hTz).2 h2
      omega
    · have e1 := (out y hTy).2 h1
      have e2 := (out z hTz).1 h2
      omega

/-- First colouring: a triangle vertex `u` whose high neighbours are pairwise non-adjacent takes a
colour of the highs. -/
theorem recipe_one (ctx : Ctx G L H) (T X : Finset V) {u v w : V} (huT : u ∈ T) (hvT : v ∈ T)
    (hwT : w ∈ T) (hTel : ∀ z ∈ T, z = u ∨ z = v ∨ z = w) (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hXT : ∀ z ∈ X, z ∉ T)
    (hX : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → (y ∈ T ∧ z ∈ T) ∨ (y = u ∨ z = u) ∨
      (y ∉ T ∧ z ∉ T ∧ ((y ∈ X ∧ z ∉ X) ∨ (y ∉ X ∧ z ∈ X))))
    (hind : ∀ y ∈ H, ∀ y' ∈ H, G.Adj u y → G.Adj u y' → ¬ G.Adj y y') : Good G L H := by
  apply general_recipe G ctx {u} (insert w X) (fun _ => False) (fun y => G.Adj u y)
  · intro y _ y' _ h
    exact False.elim h
  · exact hind
  · exact ll_shape G T X huT hvT hwT hTel huv huw hvw hXT hX
  · intro z _ hz y _ hadj
    rw [mem_singleton.mp hz] at hadj
    exact Or.inr hadj
  · intro z _ _ _ y _ _ h
    exact h

/-- Second colouring: the high neighbours of `u` are an adjacent pair `s`, `t`; `s` takes a colour of
the lows, and the lows adjacent to no `s` among `w` and `X` share it. -/
theorem recipe_two (ctx : Ctx G L H) (T X : Finset V) {u v w s t : V} (hu : u ∈ L) (hv : v ∈ L)
    (hw : w ∈ L) (huT : u ∈ T) (hvT : v ∈ T) (hwT : w ∈ T)
    (hTel : ∀ z ∈ T, z = u ∨ z = v ∨ z = w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (auv : G.Adj u v) (auw : G.Adj u w) (hXT : ∀ z ∈ X, z ∉ T)
    (hX : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → (y ∈ T ∧ z ∈ T) ∨ (y = u ∨ z = u) ∨
      (y ∉ T ∧ z ∉ T ∧ ((y ∈ X ∧ z ∉ X) ∨ (y ∉ X ∧ z ∈ X))))
    (hs : s ∈ H) (ht : t ∈ H) (hst : s ≠ t) (aus : G.Adj u s) (aut : G.Adj u t)
    (hws : ¬ G.Adj w s) (hXs : ∀ z ∈ X, ¬ G.Adj z s) : Good G L H := by
  apply general_recipe G ctx {u} (insert w X) (fun y => y = s) (fun y => y = t)
  · intro y _ y' _ h h' hadj
    exact G.ne_of_adj hadj ((show y = s from h).trans (show y' = s from h').symm)
  · intro y _ y' _ h h' hadj
    exact G.ne_of_adj hadj ((show y = t from h).trans (show y' = t from h').symm)
  · exact ll_shape G T X huT hvT hwT hTel huv huw hvw hXT hX
  · intro z _ hz y hy hadj
    rw [mem_singleton.mp hz] at hadj
    by_contra hcon
    have h1 : y ≠ s := fun h => hcon (Or.inl h)
    have h2 : y ≠ t := fun h => hcon (Or.inr h)
    exact high_nbrs_two G ctx hu hv hw hvw auv auw hy hs ht hadj aus aut h1 h2 hst
  · intro z _ _ hz y _ hadj hys
    have hys' : y = s := hys
    rw [hys'] at hadj
    rcases mem_insert.mp hz with h | h
    · rw [h] at hadj
      exact hws hadj
    · exact hXs z h hadj

/-- Colours of the lows are proper when they separate the triangle and the extra edge. -/
theorem ll_of_classification (lc : V → ℕ) {u v w a b : V}
    (hE : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
      ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨ (y = a ∧ z = b) ∨ (y = b ∧ z = a))
    (h1 : lc u ≠ lc v) (h2 : lc u ≠ lc w) (h3 : lc v ≠ lc w) (h4 : lc a ≠ lc b) :
    ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → lc y ≠ lc z := by
  intro y hy z hz hadj
  have hne := G.ne_of_adj hadj
  rcases hE y hy z hz hadj with ⟨hTy, hTz⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rcases hTy with e1 | e1 | e1 <;> rcases hTz with e2 | e2 | e2 <;> rw [e1, e2] <;>
      first
      | exact absurd (e1.trans e2.symm) hne
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm
  · rw [e1, e2]
    exact h4
  · rw [e1, e2]
    exact h4.symm

/-- Third colouring: the extra edge `a b` has `a` adjacent to both high neighbours `x`, `x'` of `u`;
then `a` takes the colour of `u`. -/
theorem recipe_three (ctx : Ctx G L H) {u v w a b x x' : V} (hu : u ∈ L) (hv : v ∈ L)
    (hw : w ∈ L) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (auv : G.Adj u v) (auw : G.Adj u w)
    (hE : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
      ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨ (y = a ∧ z = b) ∨ (y = b ∧ z = a))
    (ha : a ∈ L) (hb : b ∈ L) (aab : G.Adj a b) (hau : a ≠ u) (hav : a ≠ v) (haw : a ≠ w)
    (hbu : b ≠ u) (hbw : b ≠ w) (hx : x ∈ H) (hx' : x' ∈ H) (axx' : G.Adj x x')
    (aux : G.Adj u x) (aux' : G.Adj u x') (hwx' : ¬ G.Adj w x') (aax : G.Adj a x)
    (aax' : G.Adj a x') : Good G L H := by
  have hxx' : x ≠ x' := G.ne_of_adj axx'
  apply general_recipe G ctx {u, a} {w} (fun y => y = x')
    (fun y => y ≠ x' ∧ (y = x ∨ G.Adj a y))
  · intro y _ y' _ h h' hadj
    exact G.ne_of_adj hadj ((show y = x' from h).trans (show y' = x' from h').symm)
  · intro y hy y' hy' h h' hadj
    have hP : y ≠ x' ∧ (y = x ∨ G.Adj a y) := h
    have hP' : y' ≠ x' ∧ (y' = x ∨ G.Adj a y') := h'
    obtain ⟨hy1, hy2⟩ := hP
    obtain ⟨hy1', hy2'⟩ := hP'
    by_cases e1 : y = x
    · rw [e1] at hadj
      exact hy1' (ctx.pair x hx y' hy' x' hx' hadj axx')
    · by_cases e2 : y' = x
      · rw [e2] at hadj
        exact hy1 (ctx.pair x hx y hy x' hx' hadj.symm axx')
      · have ay : G.Adj a y := hy2.resolve_left e1
        have ay' : G.Adj a y' := hy2'.resolve_left e2
        have hl : 0 < (L.filter (G.Adj a)).card :=
          card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, aab⟩⟩
        have hh := card_four (H.filter (G.Adj a)) (mem_filter.mpr ⟨hx, aax⟩)
          (mem_filter.mpr ⟨hx', aax'⟩) (mem_filter.mpr ⟨hy, ay⟩) (mem_filter.mpr ⟨hy', ay'⟩)
          hxx' (Ne.symm e1) (Ne.symm e2) (Ne.symm hy1) (Ne.symm hy1') (G.ne_of_adj hadj)
        have hd := ctx.deg a ha
        omega
  · have eu : lcF {u, a} {w} u = 1 := lcF_one (mem_insert_self u {a})
    have ea : lcF {u, a} {w} a = 1 := lcF_one (mem_insert_of_mem (mem_singleton.mpr rfl))
    have ew : lcF {u, a} {w} w = 2 :=
      lcF_two (fun h => by
        rcases mem_insert.mp h with h | h
        · exact huw h.symm
        · exact haw (mem_singleton.mp h).symm) (mem_singleton.mpr rfl)
    have ev : lcF {u, a} {w} v = 3 :=
      lcF_three (fun h => by
        rcases mem_insert.mp h with h | h
        · exact huv h.symm
        · exact hav (mem_singleton.mp h).symm) (fun h => hvw (mem_singleton.mp h))
    have eb : lcF {u, a} {w} b = 3 :=
      lcF_three (fun h => by
        rcases mem_insert.mp h with h | h
        · exact hbu h
        · exact G.ne_of_adj aab (mem_singleton.mp h).symm) (fun h => hbw (mem_singleton.mp h))
    exact ll_of_classification G (lcF {u, a} {w}) hE (by omega) (by omega) (by omega) (by omega)
  · intro z _ hz y hy hadj
    by_cases hyx' : y = x'
    · exact Or.inl hyx'
    · refine Or.inr ⟨hyx', ?_⟩
      rcases mem_insert.mp hz with h | h
      · rw [h] at hadj
        left
        by_contra hne
        exact high_nbrs_two G ctx hu hv hw hvw auv auw hy hx hx' hadj aux aux' hne hyx' hxx'
      · rw [mem_singleton.mp h] at hadj
        exact Or.inr hadj
  · intro z _ _ hz y _ hadj hys
    have hys' : y = x' := hys
    rw [mem_singleton.mp hz, hys'] at hadj
    exact hwx' hadj

/-! ## The structure of the lows around a triangle -/

/-- Ordered adjacent pairs of lows. -/
def darts (L : Finset V) : Finset (V × V) := (L ×ˢ L).filter (fun p => G.Adj p.1 p.2)

theorem mem_darts_mk {p q : V} (hp : p ∈ L) (hq : q ∈ L) (h : G.Adj p q) :
    (p, q) ∈ darts G L := by
  unfold darts
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, h⟩

theorem card_darts (L : Finset V) :
    (darts G L).card = ∑ z ∈ L, (L.filter (G.Adj z)).card := by
  unfold darts
  rw [card_filter, sum_product]
  exact sum_congr rfl (fun z _ => (card_filter _ _).symm)

/-- Both ends in the triangle. -/
abbrev InT (u v w : V) (p : V × V) : Prop :=
  (p.1 = u ∨ p.1 = v ∨ p.1 = w) ∧ (p.2 = u ∨ p.2 = v ∨ p.2 = w)

theorem six_inside {u v w : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L) (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) (auv : G.Adj u v) (auw : G.Adj u w) (avw : G.Adj v w) :
    6 ≤ ((darts G L).filter (InT u v w)).card := by
  have m : ∀ p q : V, p ∈ L → q ∈ L → G.Adj p q → (p = u ∨ p = v ∨ p = w) →
      (q = u ∨ q = v ∨ q = w) → (p, q) ∈ (darts G L).filter (InT u v w) :=
    fun p q hp hq h h1 h2 => mem_filter.mpr ⟨mem_darts_mk G hp hq h, ⟨h1, h2⟩⟩
  exact card_six _
    (m u v hu hv auv (Or.inl rfl) (Or.inr (Or.inl rfl)))
    (m v u hv hu auv.symm (Or.inr (Or.inl rfl)) (Or.inl rfl))
    (m u w hu hw auw (Or.inl rfl) (Or.inr (Or.inr rfl)))
    (m w u hw hu auw.symm (Or.inr (Or.inr rfl)) (Or.inl rfl))
    (m v w hv hw avw (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    (m w v hw hv avw.symm (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
    (fun h => huv (congrArg Prod.fst h))
    (fun h => hvw (congrArg Prod.snd h))
    (fun h => huw (congrArg Prod.fst h))
    (fun h => huv (congrArg Prod.fst h))
    (fun h => huw (congrArg Prod.fst h))
    (fun h => huv (congrArg Prod.fst h).symm)
    (fun h => hvw (congrArg Prod.fst h))
    (fun h => huw (congrArg Prod.snd h))
    (fun h => hvw (congrArg Prod.fst h))
    (fun h => huw (congrArg Prod.fst h))
    (fun h => huv (congrArg Prod.fst h))
    (fun h => huw (congrArg Prod.fst h))
    (fun h => hvw (congrArg Prod.fst h).symm)
    (fun h => huv (congrArg Prod.snd h))
    (fun h => hvw (congrArg Prod.fst h))

/-- With a triangle of lows and one more low edge `a b`, there is no other low edge. -/
theorem classification (ctx : Ctx G L H) {u v w a b : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (auv : G.Adj u v) (auw : G.Adj u w)
    (avw : G.Adj v w) (ha : a ∈ L) (hb : b ∈ L) (aab : G.Adj a b)
    (hna : ¬ (a = u ∨ a = v ∨ a = w)) :
    ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
      ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨ (y = a ∧ z = b) ∨ (y = b ∧ z = a) := by
  intro y hy z hz ayz
  by_contra hcon
  have c1 : ¬ ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) := fun h => hcon (Or.inl h)
  have c2 : ¬ (y = a ∧ z = b) := fun h => hcon (Or.inr (Or.inl h))
  have c3 : ¬ (y = b ∧ z = a) := fun h => hcon (Or.inr (Or.inr h))
  have h6 := six_inside G hu hv hw huv huw hvw auv auw avw
  have hD : (darts G L).card ≤ 8 := by
    rw [card_darts]
    exact ctx.sum
  have n1 : ¬ InT u v w (a, b) := fun h => hna h.1
  have n2 : ¬ InT u v w (b, a) := fun h => hna h.2
  have n3 : ¬ InT u v w (y, z) := fun h => c1 ⟨h.1, h.2⟩
  have d12 : ((a, b) : V × V) ≠ (b, a) := fun h => G.ne_of_adj aab (congrArg Prod.fst h)
  have d13 : ((a, b) : V × V) ≠ (y, z) :=
    fun h => c2 ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  have d23 : ((b, a) : V × V) ≠ (y, z) :=
    fun h => c3 ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  exact three_outside (darts G L) (InT u v w) h6 hD (mem_darts_mk G ha hb aab)
    (mem_darts_mk G hb ha aab.symm) (mem_darts_mk G hy hz ayz) n1 n2 n3 d12 d13 d23

/-- Around a triangle of lows there is at most one further low edge. -/
theorem tri_structure (ctx : Ctx G L H) {u v w : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (auv : G.Adj u v) (auw : G.Adj u w)
    (avw : G.Adj v w) :
    (∀ y ∈ L, ∀ z ∈ L, G.Adj y z → (y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨
    ∃ a ∈ L, ∃ b ∈ L, G.Adj a b ∧ ¬ (a = u ∨ a = v ∨ a = w) ∧
      ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
        ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨ (y = a ∧ z = b) ∨
          (y = b ∧ z = a) := by
  by_cases hall : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
      (y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)
  · exact Or.inl hall
  · right
    have hex : ∃ y ∈ L, ∃ z ∈ L, G.Adj y z ∧
        ¬ ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) := by
      by_contra hno
      apply hall
      intro y hy z hz h
      by_contra hc
      exact hno ⟨y, hy, z, hz, h, hc⟩
    obtain ⟨y, hy, z, hz, ayz, hnot⟩ := hex
    by_cases hyT : (y = u ∨ y = v ∨ y = w)
    · have hzT : ¬ (z = u ∨ z = v ∨ z = w) := fun h => hnot ⟨hyT, h⟩
      exact ⟨z, hz, y, hy, ayz.symm, hzT,
        classification G ctx hu hv hw huv huw hvw auv auw avw hz hy ayz.symm hzT⟩
    · exact ⟨y, hy, z, hz, ayz, hyT,
        classification G ctx hu hv hw huv huw hvw auv auw avw hy hz ayz hyT⟩

/-! ## The case of a triangle of lows -/

/-- Five mutually adjacent vertices do not exist. -/
theorem no_five (ctx : Ctx G L H) {u v w x x' : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (hx : x ∈ H) (hx' : x' ∈ H) (auv : G.Adj u v) (auw : G.Adj u w) (avw : G.Adj v w)
    (aux : G.Adj u x) (aux' : G.Adj u x') (avx : G.Adj v x) (avx' : G.Adj v x')
    (awx : G.Adj w x) (awx' : G.Adj w x') (axx' : G.Adj x x') : False := by
  have lh : ∀ p ∈ L, ∀ q ∈ H, p ≠ q := fun p hp q hq h => ctx.disj p hp (by
    rw [h]
    exact hq)
  apply ctx.noK5 {u, v, w, x, x'}
  · intro z hz
    rcases mem_five.mp hz with h | h | h | h | h
    · rw [h]
      exact mem_union_left _ hu
    · rw [h]
      exact mem_union_left _ hv
    · rw [h]
      exact mem_union_left _ hw
    · rw [h]
      exact mem_union_right _ hx
    · rw [h]
      exact mem_union_right _ hx'
  · have h5 := card_five ({u, v, w, x, x'} : Finset V) (mem_five.mpr (Or.inl rfl))
      (mem_five.mpr (Or.inr (Or.inl rfl))) (mem_five.mpr (Or.inr (Or.inr (Or.inl rfl))))
      (mem_five.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (mem_five.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (G.ne_of_adj auv) (G.ne_of_adj auw) (lh u hu x hx) (lh u hu x' hx')
      (G.ne_of_adj avw) (lh v hv x hx) (lh v hv x' hx') (lh w hw x hx) (lh w hw x' hx')
      (G.ne_of_adj axx')
    have e1 := card_insert_le u ({v, w, x, x'} : Finset V)
    have e2 := card_insert_le v ({w, x, x'} : Finset V)
    have e3 := card_insert_le w ({x, x'} : Finset V)
    have e4 := card_insert_le x ({x'} : Finset V)
    have e5 : ({x'} : Finset V).card = 1 := card_singleton x'
    omega
  · intro p hp q hq hpq
    rcases mem_five.mp hp with h1 | h1 | h1 | h1 | h1 <;>
      rcases mem_five.mp hq with h2 | h2 | h2 | h2 | h2 <;> rw [h1, h2] <;>
      first
      | exact absurd (h1.trans h2.symm) hpq
      | exact auv
      | exact auv.symm
      | exact auw
      | exact auw.symm
      | exact avw
      | exact avw.symm
      | exact aux
      | exact aux.symm
      | exact aux'
      | exact aux'.symm
      | exact avx
      | exact avx.symm
      | exact avx'
      | exact avx'.symm
      | exact awx
      | exact awx.symm
      | exact awx'
      | exact awx'.symm
      | exact axx'
      | exact axx'.symm

/-- The triangle case when every low edge outside the triangle has exactly one end in `X`: either
the first colouring applies at a triangle vertex, or the high neighbours of `u` are an adjacent
pair `x`, `x'` and one of `v`, `w` is adjacent to neither. -/
theorem pairs_stage (ctx : Ctx G L H) (T X : Finset V) {u v w : V} (hu : u ∈ L) (hv : v ∈ L)
    (hw : w ∈ L) (huT : u ∈ T) (hvT : v ∈ T) (hwT : w ∈ T)
    (hTel : ∀ z ∈ T, z = u ∨ z = v ∨ z = w) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (auv : G.Adj u v) (auw : G.Adj u w) (avw : G.Adj v w) (hXT : ∀ z ∈ X, z ∉ T)
    (hX : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z → (y ∈ T ∧ z ∈ T) ∨
      (y ∉ T ∧ z ∉ T ∧ ((y ∈ X ∧ z ∉ X) ∨ (y ∉ X ∧ z ∈ X))))
    (K : ∀ x ∈ H, ∀ x' ∈ H, G.Adj x x' → G.Adj u x → G.Adj u x' →
      ((¬ G.Adj w x ∧ ¬ G.Adj w x') ∨ (¬ G.Adj v x ∧ ¬ G.Adj v x')) → Good G L H) :
    Good G L H := by
  by_cases I_u : ∀ y ∈ H, ∀ y' ∈ H, G.Adj u y → G.Adj u y' → ¬ G.Adj y y'
  · exact recipe_one G ctx T X huT hvT hwT hTel huv huw hvw hXT
      (fun y hy z hz h => (hX y hy z hz h).elim Or.inl (fun h' => Or.inr (Or.inr h'))) I_u
  by_cases I_v : ∀ y ∈ H, ∀ y' ∈ H, G.Adj v y → G.Adj v y' → ¬ G.Adj y y'
  · exact recipe_one G ctx T X hvT huT hwT
      (fun z hz => by
        rcases hTel z hz with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
      huv.symm hvw huw hXT
      (fun y hy z hz h => (hX y hy z hz h).elim Or.inl (fun h' => Or.inr (Or.inr h'))) I_v
  by_cases I_w : ∀ y ∈ H, ∀ y' ∈ H, G.Adj w y → G.Adj w y' → ¬ G.Adj y y'
  · exact recipe_one G ctx T X hwT huT hvT
      (fun z hz => by
        rcases hTel z hz with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h)
      huw.symm hvw.symm huv hXT
      (fun y hy z hz h => (hX y hy z hz h).elim Or.inl (fun h' => Or.inr (Or.inr h'))) I_w
  have ex : ∀ t : V, ¬ (∀ y ∈ H, ∀ y' ∈ H, G.Adj t y → G.Adj t y' → ¬ G.Adj y y') →
      ∃ y ∈ H, ∃ y' ∈ H, G.Adj t y ∧ G.Adj t y' ∧ G.Adj y y' := by
    intro t ht
    by_contra hno
    apply ht
    intro y hy y' hy' h1 h2 h3
    exact hno ⟨y, hy, y', hy', h1, h2, h3⟩
  obtain ⟨x, hx, x', hx', aux, aux', axx'⟩ := ex u I_u
  have eqv : ∀ t p q : V, t ∈ L → p ∈ L → q ∈ L → p ≠ q → G.Adj t p → G.Adj t q →
      ¬ (∀ y ∈ H, ∀ y' ∈ H, G.Adj t y → G.Adj t y' → ¬ G.Adj y y') →
      (G.Adj t x → G.Adj t x') ∧ (G.Adj t x' → G.Adj t x) := by
    intro t p q ht hp hq hpq atp atq hI
    obtain ⟨y, hy, y', hy', aty, aty', ayy'⟩ := ex t hI
    have hyy' : y ≠ y' := G.ne_of_adj ayy'
    constructor
    · intro atx
      by_cases e1 : x = y
      · have e : y' = x' := ctx.pair x hx y' hy' x' hx' (by
          rw [e1]
          exact ayy') axx'
        rw [← e]
        exact aty'
      · by_cases e2 : x = y'
        · have e : y = x' := ctx.pair x hx y hy x' hx' (by
            rw [e2]
            exact ayy'.symm) axx'
          rw [← e]
          exact aty
        · exact False.elim
            (high_nbrs_two G ctx ht hp hq hpq atp atq hx hy hy' atx aty aty' e1 e2 hyy')
    · intro atx'
      by_cases e1 : x' = y
      · have e : y' = x := ctx.pair x' hx' y' hy' x hx (by
          rw [e1]
          exact ayy') axx'.symm
        rw [← e]
        exact aty'
      · by_cases e2 : x' = y'
        · have e : y = x := ctx.pair x' hx' y hy x hx (by
            rw [e2]
            exact ayy'.symm) axx'.symm
          rw [← e]
          exact aty
        · exact False.elim
            (high_nbrs_two G ctx ht hp hq hpq atp atq hx' hy hy' atx' aty aty' e1 e2 hyy')
  have hv_eq := eqv v u w hv hu hw huw auv.symm avw I_v
  have hw_eq := eqv w u v hw hu hv huv auw.symm avw.symm I_w
  have hor : (¬ G.Adj w x ∧ ¬ G.Adj w x') ∨ (¬ G.Adj v x ∧ ¬ G.Adj v x') := by
    by_cases awx : G.Adj w x
    · by_cases avx : G.Adj v x
      · exact False.elim (no_five G ctx hu hv hw hx hx' auv auw avw aux aux' avx
          (hv_eq.1 avx) awx (hw_eq.1 awx) axx')
      · exact Or.inr ⟨avx, fun h => avx (hv_eq.2 h)⟩
    · exact Or.inl ⟨awx, fun h => awx (hw_eq.2 h)⟩
  exact K x hx x' hx' axx' aux aux' hor

/-- The extra edge meets the triangle at `u`. -/
theorem beta_one (ctx : Ctx G L H) {u v w a : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (ha : a ∈ L) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (auv : G.Adj u v)
    (auw : G.Adj u w) (aua : G.Adj u a) (hav : a ≠ v) (haw : a ≠ w)
    (hE : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
      ((y = u ∨ y = v ∨ y = w) ∧ (z = u ∨ z = v ∨ z = w)) ∨ (y = u ∨ z = u)) :
    Good G L H := by
  apply recipe_one G ctx {u, v, w} ∅ (mem_three.mpr (Or.inl rfl))
    (mem_three.mpr (Or.inr (Or.inl rfl))) (mem_three.mpr (Or.inr (Or.inr rfl)))
    (fun z hz => mem_three.mp hz) huv huw hvw (fun z hz => absurd hz (notMem_empty z))
  · intro y hy z hz h
    rcases hE y hy z hz h with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨mem_three.mpr h1, mem_three.mpr h2⟩
    · exact Or.inr (Or.inl h1)
  · exact indep_of_three_low G ctx hu hv hw ha hvw (Ne.symm hav) (Ne.symm haw) auv auw aua

/-- One end of the extra edge, as a singleton, separates it. -/
theorem hX_single {T : Finset V} {e e' y z : V} (heT : e ∉ T) (he'T : e' ∉ T) (hne : e ≠ e')
    (h : (y = e ∧ z = e') ∨ (y = e' ∧ z = e)) :
    y ∉ T ∧ z ∉ T ∧ ((y ∈ ({e} : Finset V) ∧ z ∉ ({e} : Finset V)) ∨
      (y ∉ ({e} : Finset V) ∧ z ∈ ({e} : Finset V))) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact ⟨heT, he'T, Or.inl ⟨mem_singleton.mpr rfl, fun h => hne (mem_singleton.mp h).symm⟩⟩
  · rw [h1, h2]
    exact ⟨he'T, heT, Or.inr ⟨fun h => hne (mem_singleton.mp h).symm, mem_singleton.mpr rfl⟩⟩

theorem triangle_case (ctx : Ctx G L H) {u v w : V} (hu : u ∈ L) (hv : v ∈ L) (hw : w ∈ L)
    (auv : G.Adj u v) (auw : G.Adj u w) (avw : G.Adj v w) : Good G L H := by
  have huv := G.ne_of_adj auv
  have huw := G.ne_of_adj auw
  have hvw := G.ne_of_adj avw
  have huT : u ∈ ({u, v, w} : Finset V) := mem_three.mpr (Or.inl rfl)
  have hvT : v ∈ ({u, v, w} : Finset V) := mem_three.mpr (Or.inr (Or.inl rfl))
  have hwT : w ∈ ({u, v, w} : Finset V) := mem_three.mpr (Or.inr (Or.inr rfl))
  have hTel : ∀ z ∈ ({u, v, w} : Finset V), z = u ∨ z = v ∨ z = w := fun z hz => mem_three.mp hz
  have hTel' : ∀ z ∈ ({u, v, w} : Finset V), z = u ∨ z = w ∨ z = v := fun z hz => by
    rcases mem_three.mp hz with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  rcases tri_structure G ctx hu hv hw huv huw hvw auv auw avw with
    hα | ⟨a, ha, b, hb, aab, hna, hE⟩
  · -- no further low edge
    have hX0 : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
        (y ∈ ({u, v, w} : Finset V) ∧ z ∈ ({u, v, w} : Finset V)) ∨
        (y ∉ ({u, v, w} : Finset V) ∧ z ∉ ({u, v, w} : Finset V) ∧
          ((y ∈ (∅ : Finset V) ∧ z ∉ (∅ : Finset V)) ∨
            (y ∉ (∅ : Finset V) ∧ z ∈ (∅ : Finset V)))) :=
      fun y hy z hz h =>
        Or.inl ⟨mem_three.mpr (hα y hy z hz h).1, mem_three.mpr (hα y hy z hz h).2⟩
    have hXT : ∀ z ∈ (∅ : Finset V), z ∉ ({u, v, w} : Finset V) :=
      fun z hz => absurd hz (notMem_empty z)
    have hX3 : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
        (y ∈ ({u, v, w} : Finset V) ∧ z ∈ ({u, v, w} : Finset V)) ∨ (y = u ∨ z = u) ∨
        (y ∉ ({u, v, w} : Finset V) ∧ z ∉ ({u, v, w} : Finset V) ∧
          ((y ∈ (∅ : Finset V) ∧ z ∉ (∅ : Finset V)) ∨
            (y ∉ (∅ : Finset V) ∧ z ∈ (∅ : Finset V)))) :=
      fun y hy z hz h => (hX0 y hy z hz h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
    apply pairs_stage G ctx {u, v, w} ∅ hu hv hw huT hvT hwT hTel huv huw hvw auv auw avw hXT hX0
    intro x hx x' hx' axx' aux aux' hor
    have hxx' := G.ne_of_adj axx'
    rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact recipe_two G ctx {u, v, w} ∅ hu hv hw huT hvT hwT hTel huv huw hvw auv auw hXT hX3
        hx' hx hxx'.symm aux' aux h2 (fun z hz => absurd hz (notMem_empty z))
    · exact recipe_two G ctx {u, v, w} ∅ hu hw hv huT hwT hvT hTel' huw huv hvw.symm auw auv
        hXT hX3 hx' hx hxx'.symm aux' aux h2 (fun z hz => absurd hz (notMem_empty z))
  · -- one further low edge `a b`, with `a` outside the triangle
    have hau : a ≠ u := fun h => hna (Or.inl h)
    have hav : a ≠ v := fun h => hna (Or.inr (Or.inl h))
    have haw : a ≠ w := fun h => hna (Or.inr (Or.inr h))
    have hab := G.ne_of_adj aab
    by_cases hbT : (b = u ∨ b = v ∨ b = w)
    · rcases hbT with hbu | hbv | hbw
      · -- the edge meets the triangle at `u`
        apply beta_one G ctx hu hv hw ha huv huw hvw auv auw
          (by
            rw [← hbu]
            exact aab.symm) hav haw
        intro y hy z hz h
        rcases hE y hy z hz h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (h2.trans hbu))
        · exact Or.inr (Or.inl (h1.trans hbu))
      · -- at `v`
        apply beta_one G ctx hv hu hw ha huv.symm hvw huw auv.symm avw
          (by
            rw [← hbv]
            exact aab.symm) hau haw
        intro y hy z hz h
        rcases hE y hy z hz h with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rcases h1 with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
          · rcases h2 with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
        · exact Or.inr (Or.inr (h2.trans hbv))
        · exact Or.inr (Or.inl (h1.trans hbv))
      · -- at `w`
        apply beta_one G ctx hw hu hv ha huw.symm hvw.symm huv auw.symm avw.symm
          (by
            rw [← hbw]
            exact aab.symm) hau hav
        intro y hy z hz h
        rcases hE y hy z hz h with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rcases h1 with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr e)
            · exact Or.inl e
          · rcases h2 with e | e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr e)
            · exact Or.inl e
        · exact Or.inr (Or.inr (h2.trans hbw))
        · exact Or.inr (Or.inl (h1.trans hbw))
    · -- the edge is disjoint from the triangle
      have hbu : b ≠ u := fun h => hbT (Or.inl h)
      have hbv : b ≠ v := fun h => hbT (Or.inr (Or.inl h))
      have hbw : b ≠ w := fun h => hbT (Or.inr (Or.inr h))
      have haT : a ∉ ({u, v, w} : Finset V) := fun h => hna (mem_three.mp h)
      have hbT' : b ∉ ({u, v, w} : Finset V) := fun h => hbT (mem_three.mp h)
      have hX0 : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
          (y ∈ ({u, v, w} : Finset V) ∧ z ∈ ({u, v, w} : Finset V)) ∨
          (y ∉ ({u, v, w} : Finset V) ∧ z ∉ ({u, v, w} : Finset V) ∧
            ((y ∈ ({a} : Finset V) ∧ z ∉ ({a} : Finset V)) ∨
              (y ∉ ({a} : Finset V) ∧ z ∈ ({a} : Finset V)))) := by
        intro y hy z hz h
        rcases hE y hy z hz h with ⟨h1, h2⟩ | h1 | h1
        · exact Or.inl ⟨mem_three.mpr h1, mem_three.mpr h2⟩
        · exact Or.inr (hX_single haT hbT' hab (Or.inl h1))
        · exact Or.inr (hX_single haT hbT' hab (Or.inr h1))
      have hXT : ∀ z ∈ ({a} : Finset V), z ∉ ({u, v, w} : Finset V) := fun z hz => by
        rw [mem_singleton.mp hz]
        exact haT
      have hX3 : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
          (y ∈ ({u, v, w} : Finset V) ∧ z ∈ ({u, v, w} : Finset V)) ∨ (y = u ∨ z = u) ∨
          (y ∉ ({u, v, w} : Finset V) ∧ z ∉ ({u, v, w} : Finset V) ∧
            ((y ∈ ({a} : Finset V) ∧ z ∉ ({a} : Finset V)) ∨
              (y ∉ ({a} : Finset V) ∧ z ∈ ({a} : Finset V)))) :=
        fun y hy z hz h => (hX0 y hy z hz h).elim Or.inl (fun h' => Or.inr (Or.inr h'))
      have hE' : ∀ y ∈ L, ∀ z ∈ L, G.Adj y z →
          ((y = u ∨ y = w ∨ y = v) ∧ (z = u ∨ z = w ∨ z = v)) ∨ (y = a ∧ z = b) ∨
            (y = b ∧ z = a) := by
        intro y hy z hz h
        rcases hE y hy z hz h with ⟨h1, h2⟩ | h1 | h1
        · refine Or.inl ⟨?_, ?_⟩
          · rcases h1 with e | e | e
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
            · exact Or.inr (Or.inl e)
          · rcases h2 with e | e | e
            · exact Or.inl e
            · exact Or.inr (Or.inr e)
            · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      apply pairs_stage G ctx {u, v, w} {a} hu hv hw huT hvT hwT hTel huv huw hvw auv auw avw
        hXT hX0
      intro x hx x' hx' axx' aux aux' hor
      have hxx' := G.ne_of_adj axx'
      by_cases aax' : G.Adj a x'
      · by_cases aax : G.Adj a x
        · rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact recipe_three G ctx hu hv hw huv huw hvw auv auw hE ha hb aab hau hav haw
              hbu hbw hx hx' axx' aux aux' h2 aax aax'
          · exact recipe_three G ctx hu hw hv huw huv hvw.symm auw auv hE' ha hb aab hau haw
              hav hbu hbv hx hx' axx' aux aux' h2 aax aax'
        · have hXs : ∀ z ∈ ({a} : Finset V), ¬ G.Adj z x := fun z hz => by
            rw [mem_singleton.mp hz]
            exact aax
          rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact recipe_two G ctx {u, v, w} {a} hu hv hw huT hvT hwT hTel huv huw hvw auv auw
              hXT hX3 hx hx' hxx' aux aux' h1 hXs
          · exact recipe_two G ctx {u, v, w} {a} hu hw hv huT hwT hvT hTel' huw huv hvw.symm
              auw auv hXT hX3 hx hx' hxx' aux aux' h1 hXs
      · have hXs : ∀ z ∈ ({a} : Finset V), ¬ G.Adj z x' := fun z hz => by
          rw [mem_singleton.mp hz]
          exact aax'
        rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact recipe_two G ctx {u, v, w} {a} hu hv hw huT hvT hwT hTel huv huw hvw auv auw
            hXT hX3 hx' hx hxx'.symm aux' aux h2 hXs
        · exact recipe_two G ctx {u, v, w} {a} hu hw hv huT hwT hvT hTel' huw huv hvw.symm
            auw auv hXT hX3 hx' hx hxx'.symm aux' aux h2 hXs

/-! ## The case without a triangle of lows -/

/-- A set of lows in which every vertex has two neighbours, without a triangle, is a 4-cycle. -/
theorem core_c4 (ctx : Ctx G L H)
    (hnt : ∀ u ∈ L, ∀ v ∈ L, ∀ w ∈ L, G.Adj u v → G.Adj u w → G.Adj v w → False) :
    ∀ A : Finset V, A ⊆ L →
      (∀ v ∈ A, ∃ y ∈ A, ∃ y' ∈ A, y ≠ y' ∧ G.Adj v y ∧ G.Adj v y') →
      ∃ g : V → Bool, ∀ y ∈ A, ∀ y' ∈ A, G.Adj y y' → g y ≠ g y' := by
  intro A hA hmin
  by_cases hne : A.Nonempty
  swap
  · refine ⟨fun _ => true, ?_⟩
    intro y hy
    exact absurd ⟨y, hy⟩ hne
  obtain ⟨u, huA⟩ := hne
  obtain ⟨a, haA, b, hbA, hab, aua, aub⟩ := hmin u huA
  have nab : ¬ G.Adj a b := fun h => hnt u (hA huA) a (hA haA) b (hA hbA) aua aub h
  obtain ⟨p, hpA, p', hp'A, hpp', aap, aap'⟩ := hmin a haA
  have hw : ∃ w ∈ A, G.Adj a w ∧ w ≠ u := by
    by_cases h : p = u
    · exact ⟨p', hp'A, aap', fun h' => hpp' (h.trans h'.symm)⟩
    · exact ⟨p, hpA, aap, h⟩
  obtain ⟨w, hwA, aaw, hwu⟩ := hw
  have hua : u ≠ a := G.ne_of_adj aua
  have hub : u ≠ b := G.ne_of_adj aub
  have haw : a ≠ w := G.ne_of_adj aaw
  have hbw : b ≠ w := fun h => nab (by
    rw [h]
    exact aaw)
  have nuw : ¬ G.Adj u w :=
    fun h => hnt a (hA haA) u (hA huA) w (hA hwA) aua.symm aaw h
  have hcard : A.card ≤ 4 := by
    have h1 : ∑ _z ∈ A, 2 ≤ ∑ z ∈ A, (A.filter (G.Adj z)).card := by
      apply sum_le_sum
      intro z hz
      obtain ⟨y, hy, y', hy', hyy', a1, a2⟩ := hmin z hz
      exact card_two _ (mem_filter.mpr ⟨hy, a1⟩) (mem_filter.mpr ⟨hy', a2⟩) hyy'
    have h2 : ∑ z ∈ A, (A.filter (G.Adj z)).card ≤ ∑ z ∈ A, (L.filter (G.Adj z)).card :=
      sum_le_sum (fun z _ => card_le_card (filter_subset_filter _ hA))
    have h3 : ∑ z ∈ A, (L.filter (G.Adj z)).card ≤ ∑ z ∈ L, (L.filter (G.Adj z)).card :=
      sum_le_sum_of_subset hA
    have h4 := ctx.sum
    rw [sum_const, smul_eq_mul] at h1
    omega
  have hall : ∀ y ∈ A, (y = u ∨ y = w) ∨ (y = a ∨ y = b) := by
    intro y hy
    by_contra hcon
    have h1 : y ≠ u := fun h => hcon (Or.inl (Or.inl h))
    have h2 : y ≠ w := fun h => hcon (Or.inl (Or.inr h))
    have h3 : y ≠ a := fun h => hcon (Or.inr (Or.inl h))
    have h4 : y ≠ b := fun h => hcon (Or.inr (Or.inr h))
    have h5 := card_five A huA haA hbA hwA hy hua hub (Ne.symm hwu) (Ne.symm h1) hab haw
      (Ne.symm h3) hbw (Ne.symm h4) (Ne.symm h2)
    omega
  have hFT : ∀ z, (z = a ∨ z = b) → ¬ (z = u ∨ z = w) := by
    intro z hz hz'
    rcases hz with e | e <;> rcases hz' with e' | e'
    · exact hua (e'.symm.trans e)
    · exact haw (e.symm.trans e')
    · exact hub (e'.symm.trans e)
    · exact hbw (e.symm.trans e')
  refine ⟨fun z => decide (z = u ∨ z = w), ?_⟩
  intro y hy y' hy' hadj
  show decide (y = u ∨ y = w) ≠ decide (y' = u ∨ y' = w)
  rcases hall y hy with c1 | c1 <;> rcases hall y' hy' with c2 | c2
  · exfalso
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2
    · exact G.ne_of_adj hadj (e1.trans e2.symm)
    · rw [e1, e2] at hadj
      exact nuw hadj
    · rw [e1, e2] at hadj
      exact nuw hadj.symm
    · exact G.ne_of_adj hadj (e1.trans e2.symm)
  · rw [decide_eq_true c1, decide_eq_false (hFT y' c2)]
    decide
  · rw [decide_eq_false (hFT y c1), decide_eq_true c2]
    decide
  · exfalso
    rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2
    · exact G.ne_of_adj hadj (e1.trans e2.symm)
    · rw [e1, e2] at hadj
      exact nab hadj
    · rw [e1, e2] at hadj
      exact nab hadj.symm
    · exact G.ne_of_adj hadj (e1.trans e2.symm)

theorem no_triangle_case (ctx : Ctx G L H)
    (hnt : ∀ u ∈ L, ∀ v ∈ L, ∀ w ∈ L, G.Adj u v → G.Adj u w → G.Adj v w → False) :
    Good G L H := by
  obtain ⟨g, hg⟩ := peel G L (core_c4 G ctx hnt)
  have val : ∀ z ∈ L, (g z = true → lcF ∅ (L.filter (fun z => g z = true)) z = 2) ∧
      (g z = false → lcF ∅ (L.filter (fun z => g z = true)) z = 3) := by
    intro z hz
    constructor
    · intro h
      exact lcF_two (notMem_empty z) (mem_filter.mpr ⟨hz, h⟩)
    · intro h
      exact lcF_three (notMem_empty z) (fun h' => by
        have h2 : g z = true := (mem_filter.mp h').2
        rw [h] at h2
        exact absurd h2 (by decide))
  apply general_recipe G ctx ∅ (L.filter (fun z => g z = true)) (fun _ => False) (fun _ => False)
  · intro y _ y' _ h
    exact False.elim h
  · intro y _ y' _ h
    exact False.elim h
  · intro y hy z hz hadj
    have hne := hg y hy z hz hadj
    cases hy' : g y <;> cases hz' : g z
    · exact absurd (hy'.trans hz'.symm) hne
    · have e1 := (val y hy).2 hy'
      have e2 := (val z hz).1 hz'
      omega
    · have e1 := (val y hy).1 hy'
      have e2 := (val z hz).2 hz'
      omega
    · exact absurd (hy'.trans hz'.symm) hne
  · intro z _ hz
    exact absurd hz (notMem_empty z)
  · intro z _ _ _ y _ _ h
    exact h

/-- The main argument, for lows and highs given abstractly. -/
theorem main (ctx : Ctx G L H) : Good G L H := by
  by_cases htri : ∃ u ∈ L, ∃ v ∈ L, ∃ w ∈ L, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w
  · obtain ⟨u, hu, v, hv, w, hw, auv, auw, avw⟩ := htri
    exact triangle_case G ctx hu hv hw auv auw avw
  · exact no_triangle_case G ctx
      (fun u hu v hv w hw auv auw avw => htri ⟨u, hu, v, hv, w, hw, auv, auw, avw⟩)

/-! ## Counting, and the statement on a set of vertices -/

/-- The lows carry at most four edges. -/
theorem low_edge_bound (L H : Finset V)
    (hL : ∀ z ∈ L, (L.filter (G.Adj z)).card + (H.filter (G.Adj z)).card = 4)
    (hH : ∀ x ∈ H, (L.filter (G.Adj x)).card + (H.filter (G.Adj x)).card = 5)
    (hone : ∀ x ∈ H, (H.filter (G.Adj x)).card ≤ 1) (hp : L.card ≤ H.card + 2) :
    ∑ z ∈ L, (L.filter (G.Adj z)).card ≤ 8 := by
  have h1 : ∑ z ∈ L, ((L.filter (G.Adj z)).card + (H.filter (G.Adj z)).card) = L.card * 4 :=
    sum_const_nat hL
  have h2 : ∑ x ∈ H, ((L.filter (G.Adj x)).card + (H.filter (G.Adj x)).card) = H.card * 5 :=
    sum_const_nat hH
  rw [sum_add_distrib] at h1 h2
  have h3 : ∑ x ∈ H, (H.filter (G.Adj x)).card ≤ H.card := by
    have h := sum_le_sum hone
    rw [sum_const, smul_eq_mul, mul_one] at h
    exact h
  have h4 : ∑ z ∈ L, (H.filter (G.Adj z)).card = ∑ x ∈ H, (L.filter (G.Adj x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun z _ => ?_))
    by_cases h : G.Adj z x
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  omega

/-- **Small cliques of highs.**  If every vertex of `S` has four or five neighbours in `S`, every
vertex with five has at most one neighbour with five, `S` contains no five mutually adjacent vertices,
and the vertices with four are at most two more than those with five, then `S` is 4-colourable. -/
theorem four_colourable (S : Finset V)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card = 4 ∨ (S.filter (G.Adj v)).card = 5)
    (hhigh : ∀ x ∈ S, (S.filter (G.Adj x)).card = 5 →
      (S.filter (fun y => G.Adj x y ∧ (S.filter (G.Adj y)).card = 5)).card ≤ 1)
    (hK5 : ∀ T : Finset V, T ⊆ S → T.card = 5 → ¬ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G.Adj a b)
    (hp : (S.filter (fun v => (S.filter (G.Adj v)).card = 4)).card ≤
      (S.filter (fun v => (S.filter (G.Adj v)).card = 5)).card + 2) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v < 4) ∧ ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
  have mL : ∀ v, v ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 4) ↔
      v ∈ S ∧ (S.filter (G.Adj v)).card = 4 := fun v => mem_filter
  have mH : ∀ v, v ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 5) ↔
      v ∈ S ∧ (S.filter (G.Adj v)).card = 5 := fun v => mem_filter
  have split : ∀ v : V,
      ((S.filter (fun v => (S.filter (G.Adj v)).card = 4)).filter (G.Adj v)).card +
        ((S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj v)).card =
      (S.filter (G.Adj v)).card := by
    intro v
    have e : S.filter (G.Adj v) =
        (S.filter (fun v => (S.filter (G.Adj v)).card = 4)).filter (G.Adj v) ∪
          (S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj v) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyS, hadj⟩ := mem_filter.mp hy
        rcases hdeg y hyS with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨(mL y).mpr ⟨hyS, h⟩, hadj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨(mH y).mpr ⟨hyS, h⟩, hadj⟩)
      · intro hy
        rcases mem_union.mp hy with h | h
        · obtain ⟨h1, hadj⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨((mL y).mp h1).1, hadj⟩
        · obtain ⟨h1, hadj⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨((mH y).mp h1).1, hadj⟩
    have hd : Disjoint
        ((S.filter (fun v => (S.filter (G.Adj v)).card = 4)).filter (G.Adj v))
        ((S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj v)) := by
      rw [disjoint_left]
      intro y h1 h2
      have a4 := ((mL y).mp (mem_filter.mp h1).1).2
      have a5 := ((mH y).mp (mem_filter.mp h2).1).2
      omega
    have c := card_union_of_disjoint hd
    rw [← e] at c
    omega
  have hone : ∀ x ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 5),
      ((S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj x)).card ≤ 1 := by
    intro x hx
    obtain ⟨hxS, hx5⟩ := (mH x).mp hx
    have hsub : (S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj x) ⊆
        S.filter (fun y => G.Adj x y ∧ (S.filter (G.Adj y)).card = 5) := by
      intro y hy
      obtain ⟨hyH, hadj⟩ := mem_filter.mp hy
      obtain ⟨hyS, hy5⟩ := (mH y).mp hyH
      exact mem_filter.mpr ⟨hyS, hadj, hy5⟩
    exact (card_le_card hsub).trans (hhigh x hxS hx5)
  have ctx : Ctx G (S.filter (fun v => (S.filter (G.Adj v)).card = 4))
      (S.filter (fun v => (S.filter (G.Adj v)).card = 5)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hv'
      have a4 := ((mL v).mp hv).2
      have a5 := ((mH v).mp hv').2
      omega
    · intro x hx y hy y' hy' a1 a2
      by_contra hne
      have h2 := card_two
        ((S.filter (fun v => (S.filter (G.Adj v)).card = 5)).filter (G.Adj x))
        (mem_filter.mpr ⟨hy, a1⟩) (mem_filter.mpr ⟨hy', a2⟩) hne
      have h1 := hone x hx
      omega
    · intro z hz
      have s := split z
      have a4 := ((mL z).mp hz).2
      omega
    · refine low_edge_bound G _ _ ?_ ?_ hone hp
      · intro z hz
        have s := split z
        have a4 := ((mL z).mp hz).2
        omega
      · intro x hx
        have s := split x
        have a5 := ((mH x).mp hx).2
        omega
    · intro T hT
      exact hK5 T (hT.trans (union_subset (filter_subset _ S) (filter_subset _ S)))
  have hgood : ∃ c : V → ℕ,
      (∀ v ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 4) ∪
        S.filter (fun v => (S.filter (G.Adj v)).card = 5), c v < 4) ∧
      ∀ y ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 4) ∪
        S.filter (fun v => (S.filter (G.Adj v)).card = 5),
      ∀ z ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 4) ∪
        S.filter (fun v => (S.filter (G.Adj v)).card = 5), G.Adj y z → c y ≠ c z :=
    main G ctx
  obtain ⟨c, hc1, hc2⟩ := hgood
  have hmem : ∀ v ∈ S, v ∈ S.filter (fun v => (S.filter (G.Adj v)).card = 4) ∪
      S.filter (fun v => (S.filter (G.Adj v)).card = 5) := by
    intro v hv
    rcases hdeg v hv with h | h
    · exact mem_union_left _ ((mL v).mpr ⟨hv, h⟩)
    · exact mem_union_right _ ((mH v).mpr ⟨hv, h⟩)
  exact ⟨c, fun v hv => hc1 v (hmem v hv), fun u hu v hv h => hc2 u (hmem u hu) v (hmem v hv) h⟩

end Main

end BK9.SmallCliques
