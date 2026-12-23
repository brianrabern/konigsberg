import Mathlib

/-!
# Nine cannot be lowered

Catlin's graph: a 5-cycle with every vertex replaced by a triangle and consecutive triangles joined
completely. It has 15 vertices, every degree equal to 8, no clique on 7 vertices, and no proper colouring
with 7 colours (an independent set has at most two vertices). So the Borodin–Kostochka statement is
false with 8 in place of 9 (`eight_fails`).
-/

namespace BK9.Sharp

open SimpleGraph Finset

/-- Two residues modulo 5 are close if they are equal or differ by one. -/
abbrev close (a b : Fin 5) : Prop := a = b ∨ a = b + 1 ∨ b = a + 1

theorem close_symm : ∀ a b : Fin 5, close a b → close b a := by decide

theorem card_close : ∀ i : Fin 5, (Finset.univ.filter (fun j => close i j)).card = 3 := by decide

/-- Three distinct residues are never pairwise close (the 5-cycle has no triangle). -/
theorem no_three_close :
    ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → close a b → close a c → close b c → False := by decide

/-- Three residues are never pairwise far (the 5-cycle has no independent set of three vertices). -/
theorem no_three_far : ∀ a b c : Fin 5, ¬ close a b → ¬ close a c → ¬ close b c → False := by decide

/-- Catlin's graph. -/
def catlin : SimpleGraph (Fin 5 × Fin 3) where
  Adj x y := x ≠ y ∧ close x.1 y.1
  symm := by
    first
      | exact ⟨fun x y h => ⟨h.1.symm, close_symm _ _ h.2⟩⟩
      | exact fun x y h => ⟨h.1.symm, close_symm _ _ h.2⟩
  loopless := by
    first
      | exact ⟨fun x h => h.1 rfl⟩
      | exact fun x h => h.1 rfl

theorem catlin_adj {x y : Fin 5 × Fin 3} : catlin.Adj x y ↔ x ≠ y ∧ close x.1 y.1 := Iff.rfl

instance : DecidableRel catlin.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ close x.1 y.1))

/-- Every degree is at most 8. -/
theorem catlin_degree_le (v : Fin 5 × Fin 3) : catlin.degree v ≤ 8 := by
  have hsub : catlin.neighborFinset v ⊆
      ((Finset.univ.filter (fun j => close v.1 j)) ×ˢ (Finset.univ : Finset (Fin 3))).erase v := by
    intro w hw
    rw [mem_neighborFinset] at hw
    have hadj := catlin_adj.mp hw
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_filter]
    exact ⟨hadj.1.symm, ⟨Finset.mem_univ _, hadj.2⟩, Finset.mem_univ _⟩
  have hv : v ∈ (Finset.univ.filter (fun j => close v.1 j)) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    rw [Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, Or.inl rfl⟩, Finset.mem_univ _⟩
  have h2 : (((Finset.univ.filter (fun j => close v.1 j)) ×ˢ
      (Finset.univ : Finset (Fin 3))).erase v).card = 8 := by
    rw [Finset.card_erase_of_mem hv, Finset.card_product, card_close]
    simp
  have h1 := Finset.card_le_card hsub
  rw [h2] at h1
  exact h1

/-- There is no clique on 7 vertices. -/
theorem catlin_cliqueFree : catlin.CliqueFree 7 := by
  intro s hs
  have hsub : s ⊆ (s.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 3)) := by
    intro x hx
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩
  have h1 := Finset.card_le_card hsub
  have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  rw [Finset.card_product, hs.card_eq, hu] at h1
  have h3 : 2 < (s.image Prod.fst).card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
  have hxy := catlin_adj.mp (hs.isClique (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
    (fun h => hab (congrArg Prod.fst h)))
  have hxz := catlin_adj.mp (hs.isClique (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hz)
    (fun h => hac (congrArg Prod.fst h)))
  have hyz := catlin_adj.mp (hs.isClique (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hz)
    (fun h => hbc (congrArg Prod.fst h)))
  exact no_three_close _ _ _ hab hac hbc hxy.2 hxz.2 hyz.2

/-- There is no proper colouring with 7 colours. -/
theorem catlin_not_colorable : ¬ catlin.Colorable 7 := by
  rintro ⟨c⟩
  have hcard : Fintype.card (Fin 7) * 2 < Fintype.card (Fin 5 × Fin 3) := by simp
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun v => c v) hcard
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hy
  rw [Finset.mem_filter] at hu hv hw
  have key : ∀ p q : Fin 5 × Fin 3, p ≠ q → c p = c q → ¬ close p.1 q.1 := by
    intro p q hpq hc hcl
    exact c.valid (catlin_adj.mpr ⟨hpq, hcl⟩) hc
  exact no_three_far _ _ _ (key u v huv (hu.2.trans hv.2.symm)) (key u w huw (hu.2.trans hw.2.symm))
    (key v w hvw (hv.2.trans hw.2.symm))

/-- **Nine is best possible.** The statement with 8 in place of 9 is false. -/
theorem eight_fails :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ 8) → G.CliqueFree 8 → G.Colorable 7 := by
  intro h
  exact catlin_not_colorable
    (h _ catlin catlin_degree_le (catlin_cliqueFree.mono (by norm_num)))

end BK9.Sharp

#print axioms BK9.Sharp.eight_fails
