import BK9.Partition

/-!
# The first step for any split `a + r = 8`, and the split `6 + 2`

Ours, built on the general lemmas of `proofs/k6-free` (cvlessis/bkdb, commit a55194f): `ColOn`, `Crit`,
`degIn`, `e2`, `colOn_union_add`, `colOn_split`, `colOn_of_degIn_lt`, `tight_clique`.  That proof works with
the split `5 + 3`.  Here the same first step is done for every split, so that it can be used with `6 + 2`,
which is the split a proof of `K₇` needs.

* `Opt.hole_left`: at an optimal state, the hole lies in a clique on `a + 1` vertices inside `A + h`, or
  it has at least `a + 1` neighbours in `A`.
* `k7_or_seven_two`: if `Δ ≤ 9` and `G` is not 8-colourable, then `G` contains a `K₇`, or some 8-critical
  set has an optimal `(6, 2)` state whose hole has degree nine, with exactly seven neighbours in the
  6-colourable side and two in the bipartite side.
* `Opt.six_two_removable`, `Opt.six_two_of_high`: there, a vertex `v` of `A + h` with `A + h - v`
  6-colourable has six or seven neighbours in `A + h`, and with seven it is the hole of an optimal state.
-/

open Finset

namespace BK9.Split

open BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A state for the split `a + r`: hole `h`, an `a`-colourable `A` and an `r`-colourable `R`
partitioning `U - h`. -/
def Feas (G : SimpleGraph V) (a r : ℕ) (U : Finset V) (h : V) (A R : Finset V) : Prop :=
  h ∈ U ∧ A ∪ R = U.erase h ∧ Disjoint A R ∧ ColOn G A a ∧ ColOn G R r

/-- A state with the least number of edges inside the two sides. -/
def Opt (G : SimpleGraph V) [DecidableRel G.Adj] (a r : ℕ) (U : Finset V) (h : V)
    (A R : Finset V) : Prop :=
  Feas G a r U h A R ∧ ∀ h' A' R', Feas G a r U h' A' R' →
    (e2 G A : ℤ) + (e2 G R : ℤ) ≤ (e2 G A' : ℤ) + (e2 G R' : ℤ)

variable {a r : ℕ} {U A R : Finset V} {h : V}

theorem Feas.notMem_left (hf : Feas G a r U h A R) : h ∉ A := fun hA => by
  have hm : h ∈ U.erase h := by rw [← hf.2.1]; exact mem_union_left R hA
  exact (mem_erase.mp hm).1 rfl

theorem Feas.notMem_right (hf : Feas G a r U h A R) : h ∉ R := fun hR => by
  have hm : h ∈ U.erase h := by rw [← hf.2.1]; exact mem_union_right A hR
  exact (mem_erase.mp hm).1 rfl

theorem Feas.left_union (hf : Feas G a r U h A R) : insert h A ∪ R = U := by
  rw [insert_union, hf.2.1, insert_erase hf.1]

theorem Feas.union_right (hf : Feas G a r U h A R) : A ∪ insert h R = U := by
  rw [union_insert, hf.2.1, insert_erase hf.1]

theorem Feas.not_colOn_left (hU : Crit G 8 U) (har : a + r = 8) (hf : Feas G a r U h A R) :
    ¬ ColOn G (insert h A) a := fun hc => by
  have hc' := colOn_union_add hc hf.2.2.2.2
  rw [hf.left_union, har] at hc'
  exact hU.1 hc'

theorem Feas.not_colOn_right (hU : Crit G 8 U) (har : a + r = 8) (hf : Feas G a r U h A R) :
    ¬ ColOn G (insert h R) r := fun hc => by
  have hc' := colOn_union_add hf.2.2.2.1 hc
  rw [hf.union_right, har] at hc'
  exact hU.1 hc'

theorem Feas.le_left (hU : Crit G 8 U) (har : a + r = 8) (hf : Feas G a r U h A R) :
    a ≤ degIn G A h := by
  by_contra hlt
  refine hf.not_colOn_left hU har (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_left]
    exact hf.2.2.2.1
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feas.le_right (hU : Crit G 8 U) (har : a + r = 8) (hf : Feas G a r U h A R) :
    r ≤ degIn G R h := by
  by_contra hlt
  refine hf.not_colOn_right hU har (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_right]
    exact hf.2.2.2.2
  · rw [degIn_insert_self]
    exact not_le.mp hlt

/-- Moving the hole inside `A + h`. -/
theorem Feas.move_left (hf : Feas G a r U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) a) : Feas G a r U v ((insert h A).erase v) R := by
  have hJ := hf.left_union
  have hvR : v ∉ R := by
    intro hvR
    rcases mem_insert.mp hv with e | hvA
    · exact hf.notMem_right (e ▸ hvR)
    · exact disjoint_left.mp hf.2.2.1 hvA hvR
  refine ⟨hJ ▸ mem_union_left R hv, ?_, ?_, hc, hf.2.2.2.2⟩
  · rw [← hJ, erase_union_distrib, erase_eq_of_notMem hvR]
  · rw [disjoint_left]
    intro x hx hxR
    rcases mem_insert.mp (mem_erase.mp hx).2 with e | hxA
    · exact hf.notMem_right (e ▸ hxR)
    · exact disjoint_left.mp hf.2.2.1 hxA hxR

/-- At an optimum no vertex that can be made the hole within `A + h` has more neighbours there than
the hole. -/
theorem Opt.degIn_left_le (ho : Opt G a r U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) a) : degIn G (insert h A) v ≤ degIn G A h := by
  have h0 := ho.2 _ _ _ (ho.1.move_left hv hc)
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) ho.1.notMem_left
  omega

/-- **The first step for any split.**  At an optimal state the hole lies in a clique on `a + 1`
vertices inside `A + h`, or it has at least `a + 1` neighbours in `A`. -/
theorem Opt.hole_left (hU : Crit G 8 U) (har : a + r = 8) (ha : 3 ≤ a)
    (ho : Opt G a r U h A R) :
    (∃ Q ⊆ insert h A, h ∈ Q ∧ G.IsNClique (a + 1) Q) ∨ a + 1 ≤ degIn G A h := by
  have hle := ho.1.le_left hU har
  rcases Nat.lt_or_ge (degIn G A h) (a + 1) with hlt | hge
  · left
    have heq : degIn G A h = a := by omega
    obtain ⟨Q, hQJ, hhQ, hQ, -⟩ := tight_clique (k := a) ha (mem_insert_self h A)
      (ho.1.not_colOn_left hU har)
      (by rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1)
      (by rw [degIn_insert_self]; exact heq)
      (fun v hv hc => heq ▸ ho.degIn_left_le hv hc)
    exact ⟨Q, hQJ, hhQ, hQ⟩
  · exact Or.inr hge

variable [Fintype V]

theorem exists_opt (hU : Crit G 8 U) (har : a + r = 8) : ∃ h A R, Opt G a r U h A R := by
  classical
  obtain ⟨h, hh⟩ := hU.nonempty
  have h8 : ColOn G (U.erase h) (a + r) := by rw [har]; exact hU.2 h hh
  obtain ⟨A, R, hAR, hdis, hA, hR⟩ := colOn_split (a := a) (r := r) h8
  let s : Finset (V × Finset V × Finset V) :=
    univ.filter fun t => Feas G a r U t.1 t.2.1 t.2.2
  have hne : s.Nonempty := ⟨(h, A, R), mem_filter.mpr ⟨mem_univ _, hh, hAR, hdis, hA, hR⟩⟩
  obtain ⟨t, ht, hmin⟩ :=
    exists_min_image s (fun t => (e2 G t.2.1 : ℤ) + (e2 G t.2.2 : ℤ)) hne
  refine ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2, fun h' A' R' hf => ?_⟩
  exact hmin (h', A', R') (mem_filter.mpr ⟨mem_univ _, hf⟩)

/-- **The split `6 + 2` in a graph with no `K₇`.**  The hole of an optimal state has degree nine:
seven neighbours in the 6-colourable side and two in the bipartite side. -/
theorem Opt.six_two (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) :
    degIn G A h = 7 ∧ degIn G R h = 2 ∧ G.degree h = 9 := by
  have h1 : 7 ≤ degIn G A h := by
    rcases ho.hole_left hU rfl (by norm_num) with ⟨Q, -, -, hQ⟩ | h7
    · exact absurd hQ (hK Q)
    · exact h7
  have h2 := ho.1.le_right hU rfl
  have h3 : degIn G A h + degIn G R h ≤ G.degree h := by
    rw [← degIn_union ho.1.2.2.1]
    exact degIn_le_degree _ _
  have h4 := hΔ h
  omega

/-- There, a vertex whose removal leaves `A + h` 6-colourable has six or seven neighbours in
`A + h`. -/
theorem Opt.six_two_removable (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 6) :
    degIn G (insert h A) v = 6 ∨ degIn G (insert h A) v = 7 := by
  have h1 := ho.degIn_left_le hv hc
  rw [(ho.six_two hU hΔ hK).1] at h1
  have h2 : 6 ≤ degIn G (insert h A) v := by
    by_contra hlt
    exact ho.1.not_colOn_left hU rfl (colOn_of_degIn_lt hc (not_le.mp hlt))
  omega

/-- With seven, it is the hole of an optimal state with the same bipartite side. -/
theorem Opt.six_two_of_high (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) {v : V} (hv : v ∈ insert h A)
    (hc : ColOn G ((insert h A).erase v) 6) (h7 : degIn G (insert h A) v = 7) :
    Opt G 6 2 U v ((insert h A).erase v) R := by
  refine ⟨ho.1.move_left hv hc, fun h' A' R' hf => ?_⟩
  have h0 := ho.2 h' A' R' hf
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) ho.1.notMem_left
  have h3 := (ho.six_two hU hΔ hK).1
  omega

/-- **`K₇`, or a hole of type (7, 2).**  If every degree is at most nine and `G` is not
8-colourable, then `G` contains a clique on seven vertices, or some 8-critical set has an optimal
`(6, 2)` state whose hole has degree nine, seven neighbours in `A` and two in `R`. -/
theorem k7_or_seven_two (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 7 Q) ∨
      ∃ (U : Finset V) (h : V) (A R : Finset V), Crit G 8 U ∧ Opt G 6 2 U h A R ∧
        degIn G A h = 7 ∧ degIn G R h = 2 ∧ G.degree h = 9 := by
  rcases Classical.em (∃ Q : Finset V, G.IsNClique 7 Q) with hQ | hQ
  · exact Or.inl hQ
  · right
    have hK : G.CliqueFree 7 := fun Q hQ' => hQ ⟨Q, hQ'⟩
    rw [← colOn_univ_iff] at hno
    obtain ⟨U, -, hU⟩ := exists_crit univ hno
    obtain ⟨h, A, R, ho⟩ := exists_opt (a := 6) (r := 2) hU rfl
    exact ⟨U, h, A, R, hU, ho, ho.six_two hU hΔ hK⟩

end BK9.Split
