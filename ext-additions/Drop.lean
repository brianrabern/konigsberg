import BK9.Partition

/-!
# Dropping one colour class: a critical graph one level down with a vertex of degree seven

An addition to `proofs/k6-free` of `github.com/cvlessis/bkdb` (commit `a55194f`); put this file at
`BK9/Drop.lean`.  It uses `BK9/Partition.lean` (and through it `BK9/Brooks.lean`) for `ColOn`,
`Crit`, `degIn`.

`exists_low_critical`: let `U` be 8-critical in a graph of maximum degree at most nine and `v ∈ U`.
Then there are an independent set `T ⊆ U - v`, meeting the neighbourhood of every other vertex of
`U - T`, and a set `F ⊆ U - T` through `v` that is not 7-colourable while every `F - u` is, in
which every vertex has seven or eight neighbours and `v` has exactly seven.

This is the construction in the proof of Theorem 4.4 of L. Rabern, *Coloring graphs with dense
neighborhoods* (delete a colour class of a colouring of `G - v` that is as large as possible), for
an arbitrary vertex `v`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The vertices of `U - v` with colour `7`. -/
abbrev cls7 (U : Finset V) (v : V) (c : V → ℕ) : Finset V :=
  (U.erase v).filter fun w => c w = 7

/-- `c` is an 8-colouring of `U - v` in which colour `7` appears on `d_U(v) - 7` neighbours of
`v` (once if `v` has eight neighbours in `U`, twice if it has nine). -/
abbrev GoodCol (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) (c : V → ℕ) :
    Prop :=
  (∀ w ∈ U.erase v, c w < 8) ∧
  (∀ x ∈ U.erase v, ∀ y ∈ U.erase v, G.Adj x y → c x ≠ c y) ∧
  degIn G U v - 7 ≤ ((anchors G U v).filter fun x => c x = 7).card

theorem exists_goodCol {U : Finset V} (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) {v : V}
    (hv : v ∈ U) : ∃ c, GoodCol G U v c := by
  have hd8 : 8 ≤ degIn G U v := by
    by_contra hlt
    exact hU.1 (colOn_of_degIn_lt (hU.2 v hv) (not_le.mp hlt))
  have hd9 : degIn G U v ≤ 9 := (degIn_le_degree U v).trans (hΔ v)
  obtain ⟨c0, h01, h02⟩ := hU.2 v hv
  have hcard : (anchors G U v).card = degIn G U v := rfl
  have key : ∃ a, a < 8 ∧
      degIn G U v - 7 ≤ ((anchors G U v).filter fun x => c0 x = a).card := by
    by_cases h9 : degIn G U v = 9
    · have hlt : (range 8).card < (anchors G U v).card := by
        rw [card_range, hcard]
        omega
      obtain ⟨x, hx, y, hy, hxy, hc⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f := c0) hlt
        (fun z hz => mem_range.mpr (h01 z (mem_erase_of_mem_anchors hz)))
      refine ⟨c0 x, h01 x (mem_erase_of_mem_anchors hx), ?_⟩
      have h1 : 1 < ((anchors G U v).filter fun z => c0 z = c0 x).card :=
        one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩, y, mem_filter.mpr ⟨hy, hc.symm⟩, hxy⟩
      omega
    · have hpos : 0 < (anchors G U v).card := by
        rw [hcard]
        omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      refine ⟨c0 x, h01 x (mem_erase_of_mem_anchors hx), ?_⟩
      have h1 : 0 < ((anchors G U v).filter fun z => c0 z = c0 x).card :=
        card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
      omega
  obtain ⟨a, ha, hcount⟩ := key
  have hsw : ∀ n, n < 8 → Equiv.swap a 7 n < 8 := by
    intro n hn
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨fun w => Equiv.swap a 7 (c0 w), fun w hw => hsw _ (h01 w hw),
    fun x hx y hy hxy h => h02 x hx y hy hxy ((Equiv.swap a 7).injective h), ?_⟩
  refine hcount.trans (card_le_card ?_)
  intro z hz
  obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨hz1, ?_⟩
  show Equiv.swap a 7 (c0 z) = 7
  rw [hz2, Equiv.swap_apply_left]

/-- **One level down.**  An independent set `T` and a 7-critical set `F ⊆ U - T` through `v` with
all degrees seven or eight and `v` of degree seven. -/
theorem exists_low_critical {U : Finset V} (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    {v : V} (hv : v ∈ U) :
    ∃ T F : Finset V, T ⊆ U.erase v ∧ (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧
      (∀ u ∈ U.erase v, u ∉ T → ∃ t ∈ T, G.Adj u t) ∧
      F ⊆ U \ T ∧ v ∈ F ∧ Crit G 7 F ∧ degIn G F v = 7 ∧
      ∀ u ∈ F, 7 ≤ degIn G F u ∧ degIn G F u ≤ 8 := by
  classical
  have hd8 : 8 ≤ degIn G U v := by
    by_contra hlt
    exact hU.1 (colOn_of_degIn_lt (hU.2 v hv) (not_le.mp hlt))
  have hd9 : degIn G U v ≤ 9 := (degIn_le_degree U v).trans (hΔ v)
  have hSne : ((U.erase v).powerset.filter
      fun T => ∃ c, GoodCol G U v c ∧ cls7 U v c = T).Nonempty := by
    obtain ⟨c, hc⟩ := exists_goodCol hU hΔ hv
    exact ⟨cls7 U v c, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), c, hc, rfl⟩⟩
  obtain ⟨T, hTS, hmax⟩ := exists_max_image _ card hSne
  obtain ⟨-, c, hc, rfl⟩ := mem_filter.mp hTS
  have hTsub : cls7 U v c ⊆ U.erase v := filter_subset _ _
  have hTU : cls7 U v c ⊆ U := hTsub.trans (erase_subset _ _)
  have hmemT : ∀ w, w ∈ cls7 U v c ↔ w ∈ U.erase v ∧ c w = 7 := fun w => mem_filter
  have hindep : ∀ x ∈ cls7 U v c, ∀ y ∈ cls7 U v c, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := (hmemT x).mp hx
    obtain ⟨hy1, hy2⟩ := (hmemT y).mp hy
    exact hc.2.1 x hx1 y hy1 hxy (hx2.trans hy2.symm)
  -- the class is as large as possible, so it meets every other neighbourhood
  have hdom : ∀ u ∈ U.erase v, u ∉ cls7 U v c → ∃ t ∈ cls7 U v c, G.Adj u t := by
    intro u hu huT
    by_contra hno
    push Not at hno
    have hgood : GoodCol G U v (Function.update c u 7) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        by_cases hwu : w = u
        · rw [hwu, Function.update_self]
          norm_num
        · rw [Function.update_of_ne hwu]
          exact hc.1 w hw
      · intro x hx y hy hxy
        by_cases hxu : x = u
        · have hyu : y ≠ u := fun h => G.ne_of_adj hxy (hxu.trans h.symm)
          rw [hxu, Function.update_self, Function.update_of_ne hyu]
          intro h7
          exact hno y ((hmemT y).mpr ⟨hy, h7.symm⟩) (hxu ▸ hxy)
        · by_cases hyu : y = u
          · rw [hyu, Function.update_self, Function.update_of_ne hxu]
            intro h7
            exact hno x ((hmemT x).mpr ⟨hx, h7⟩) (hyu ▸ hxy.symm)
          · rw [Function.update_of_ne hxu, Function.update_of_ne hyu]
            exact hc.2.1 x hx y hy hxy
      · refine hc.2.2.trans (card_le_card ?_)
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨hz1, ?_⟩
        have hzu : z ≠ u := by
          intro h
          exact huT (h ▸ (hmemT z).mpr ⟨mem_erase_of_mem_anchors hz1, hz2⟩)
        show Function.update c u 7 z = 7
        rw [Function.update_of_ne hzu]
        exact hz2
    have hsub : insert u (cls7 U v c) ⊆ cls7 U v (Function.update c u 7) := by
      intro w hw
      rcases mem_insert.mp hw with hwu | hwT
      · refine mem_filter.mpr ⟨hwu ▸ hu, ?_⟩
        show Function.update c u 7 w = 7
        rw [hwu, Function.update_self]
      · obtain ⟨hw1, hw2⟩ := (hmemT w).mp hwT
        have hwu : w ≠ u := fun h => huT (h ▸ hwT)
        refine mem_filter.mpr ⟨hw1, ?_⟩
        show Function.update c u 7 w = 7
        rw [Function.update_of_ne hwu]
        exact hw2
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem huT] at h1
    have h2 := hmax (cls7 U v (Function.update c u 7))
      (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), Function.update c u 7, hgood, rfl⟩)
    omega
  -- `U - T` is not 7-colourable
  have hT1 : ColOn G (cls7 U v c) 1 :=
    ⟨fun _ => 0, fun _ _ => Nat.zero_lt_one, fun x hx y hy hxy => absurd hxy (hindep x hx y hy)⟩
  have hH7 : ¬ ColOn G (U \ cls7 U v c) 7 := by
    intro hH
    have h8 := colOn_union_add hH hT1
    rw [sdiff_union_of_subset hTU] at h8
    exact hU.1 h8
  obtain ⟨F, hFH, hF⟩ := exists_crit (U \ cls7 U v c) hH7
  -- `v ∈ F`, since `U - T - v` is coloured by the other seven colours
  have hcol : ColOn G ((U \ cls7 U v c).erase v) 7 := by
    refine ⟨c, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwv, hwH⟩ := mem_erase.mp hw
      obtain ⟨hwU, hwT⟩ := mem_sdiff.mp hwH
      have hwe : w ∈ U.erase v := mem_erase.mpr ⟨hwv, hwU⟩
      have h8 := hc.1 w hwe
      have h7 : c w ≠ 7 := fun h => hwT ((hmemT w).mpr ⟨hwe, h⟩)
      omega
    · intro x hx y hy hxy
      obtain ⟨hxv, hxH⟩ := mem_erase.mp hx
      obtain ⟨hyv, hyH⟩ := mem_erase.mp hy
      exact hc.2.1 x (mem_erase.mpr ⟨hxv, (mem_sdiff.mp hxH).1⟩) y
        (mem_erase.mpr ⟨hyv, (mem_sdiff.mp hyH).1⟩) hxy
  have hvF : v ∈ F := by
    by_contra hvF
    refine hF.1 (hcol.mono ?_)
    intro w hw
    exact mem_erase.mpr ⟨fun h => hvF (h ▸ hw), hFH hw⟩
  -- degrees
  have hlow : ∀ u ∈ F, 7 ≤ degIn G F u := by
    intro u hu
    by_contra hlt
    exact hF.1 (colOn_of_degIn_lt (hF.2 u hu) (not_le.mp hlt))
  have hsplit : ∀ u, degIn G U u = degIn G (U \ cls7 U v c) u + degIn G (cls7 U v c) u := by
    intro u
    have h := degIn_union (G := G) (sdiff_disjoint : Disjoint (U \ cls7 U v c) (cls7 U v c)) u
    rwa [sdiff_union_of_subset hTU] at h
  have hTv : degIn G U v - 7 ≤ degIn G (cls7 U v c) v := by
    refine hc.2.2.trans (card_le_card ?_)
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
    exact mem_anchors.mpr
      ⟨(hmemT z).mpr ⟨mem_erase_of_mem_anchors hz1, hz2⟩, (mem_anchors.mp hz1).2⟩
  have hvdeg : degIn G F v ≤ 7 := by
    have h1 := degIn_mono (G := G) hFH v
    have h2 := hsplit v
    omega
  have hup : ∀ u ∈ F, degIn G F u ≤ 8 := by
    intro u hu
    by_cases huv : u = v
    · rw [huv]
      omega
    · obtain ⟨huU, huT⟩ := mem_sdiff.mp (hFH hu)
      obtain ⟨t, htT, hut⟩ := hdom u (mem_erase.mpr ⟨huv, huU⟩) huT
      have hpos : 0 < degIn G (cls7 U v c) u := degIn_pos_iff.mpr ⟨t, htT, hut⟩
      have h1 := degIn_mono (G := G) hFH u
      have h2 := hsplit u
      have h3 := (degIn_le_degree U u).trans (hΔ u)
      omega
  exact ⟨cls7 U v c, F, hTsub, hindep, hdom, hFH, hvF, hF,
    le_antisymm hvdeg (hlow v hvF), fun u hu => ⟨hlow u hu, hup u hu⟩⟩

end BK9.K6Free
