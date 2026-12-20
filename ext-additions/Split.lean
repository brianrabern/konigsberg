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
* `Opt.six_two_right`: there, every vertex that can be made the hole on the bipartite side is again a hole
  with seven neighbours in `A` and two on the bipartite side.
* `Opt.six_two_degIn_J_le`, `Opt.six_two_exists_crit` (no assumption on cliques): at an optimal `(6, 2)`
  state every vertex of `A + h` has at most seven neighbours there, and `A + h` contains a 7-critical set
  through the hole with all degrees six or seven.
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

/-- Moving the hole inside `R + h`. -/
theorem Feas.move_right (hf : Feas G a r U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) r) : Feas G a r U v A ((insert h R).erase v) := by
  have hJ := hf.union_right
  have hvA : v ∉ A := by
    intro hvA
    rcases mem_insert.mp hv with e | hvR
    · exact hf.notMem_left (e ▸ hvA)
    · exact disjoint_left.mp hf.2.2.1 hvA hvR
  refine ⟨hJ ▸ mem_union_right A hv, ?_, ?_, hf.2.2.2.1, hc⟩
  · rw [← hJ, erase_union_distrib, erase_eq_of_notMem hvA]
  · rw [disjoint_left]
    intro x hxA hx
    rcases mem_insert.mp (mem_erase.mp hx).2 with e | hxR
    · exact hf.notMem_left (e ▸ hxA)
    · exact disjoint_left.mp hf.2.2.1 hxA hxR

theorem Opt.degIn_right_le (ho : Opt G a r U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) r) : degIn G (insert h R) v ≤ degIn G R h := by
  have h0 := ho.2 _ _ _ (ho.1.move_right hv hc)
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) ho.1.notMem_right
  omega

/-- Moving a vertex of `A` to `R`. -/
theorem Feas.cross (hf : Feas G a r U h A R) {v : V} (hv : v ∈ A)
    (hc : ColOn G (insert v R) r) : Feas G a r U h (A.erase v) (insert v R) := by
  refine ⟨hf.1, ?_, ?_, hf.2.2.2.1.mono (erase_subset _ _), hc⟩
  · rw [← hf.2.1]
    ext x
    simp only [mem_union, mem_erase, mem_insert]
    constructor
    · rintro (⟨-, hx⟩ | rfl | hx)
      · exact Or.inl hx
      · exact Or.inl hv
      · exact Or.inr hx
    · rintro (hx | hx)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inl ⟨hxv, hx⟩
      · exact Or.inr (Or.inr hx)
  · rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.mp hx' with rfl | hxR
    · exact (mem_erase.mp hx).1 rfl
    · exact disjoint_left.mp hf.2.2.1 (mem_erase.mp hx).2 hxR

/-- At an optimum, a vertex of `A` that could join `R` has no more neighbours in `A` than in `R`. -/
theorem Opt.cross_le (ho : Opt G a r U h A R) {v : V} (hv : v ∈ A)
    (hc : ColOn G (insert v R) r) : degIn G A v ≤ degIn G R v := by
  have hvR : v ∉ R := fun hvR => disjoint_left.mp ho.1.2.2.1 hv hvR
  have h0 := ho.2 _ _ _ (ho.1.cross hv hc)
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) hvR
  omega

theorem Feas.disjoint_left (hf : Feas G a r U h A R) : Disjoint (insert h A) R :=
  disjoint_insert_left.mpr ⟨hf.notMem_right, hf.2.2.1⟩

/-- **At an optimal `(6, 2)` state every vertex of `A + h` has at most seven neighbours in `A + h`**,
whether or not it can be made the hole.  (No assumption on cliques.) -/
theorem Opt.six_two_degIn_J_le (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Opt G 6 2 U h A R) {v : V} (hv : v ∈ insert h A) : degIn G (insert h A) v ≤ 7 := by
  have hsum : degIn G (insert h A) v + degIn G R v ≤ G.degree v := by
    rw [← degIn_union ho.1.disjoint_left]
    exact degIn_le_degree _ _
  have h9 := hΔ v
  rcases mem_insert.mp hv with rfl | hvA
  · have h2 := ho.1.le_right hU rfl
    omega
  · have hins : degIn G (insert h A) v = degIn G A v + if G.Adj v h then 1 else 0 :=
      degIn_insert_of_notMem ho.1.notMem_left
    by_cases hc : ColOn G (insert v R) 2
    · have h1 := ho.cross_le hvA hc
      split_ifs at hins <;> omega
    · have h2 : 2 ≤ degIn G R v := by
        by_contra hlt
        have hvR : v ∉ R := fun hvR => disjoint_left.mp ho.1.2.2.1 hvA hvR
        refine hc (colOn_of_degIn_lt (v := v) ?_ ?_)
        · rw [erase_insert hvR]
          exact ho.1.2.2.2.2
        · rw [degIn_insert_self]
          exact not_le.mp hlt
      omega

/-- **A 7-critical set with all degrees six or seven, through the hole.**  At an optimal `(6, 2)`
state, `A + h` contains a set that is not 6-colourable, all of whose proper subsets are, in which
every vertex has six or seven neighbours; it contains the hole. -/
theorem Opt.six_two_exists_crit (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Opt G 6 2 U h A R) :
    ∃ F ⊆ insert h A, h ∈ F ∧ Crit G 6 F ∧ ∀ u ∈ F, 6 ≤ degIn G F u ∧ degIn G F u ≤ 7 := by
  obtain ⟨F, hFJ, hF⟩ := exists_crit (insert h A) (ho.1.not_colOn_left hU rfl)
  refine ⟨F, hFJ, ?_, hF, fun u hu => ⟨hF.le_degIn hu, ?_⟩⟩
  · by_contra hh
    have hFA : F ⊆ A := by
      intro x hx
      rcases mem_insert.mp (hFJ hx) with e | hxA
      · exact absurd (e ▸ hx) hh
      · exact hxA
    exact hF.1 (ho.1.2.2.2.1.mono hFA)
  · exact (degIn_mono hFJ u).trans (ho.six_two_degIn_J_le hU hΔ (hFJ hu))

/-- **In a graph with no `K₇`: every vertex that can be made the hole on the bipartite side is a
hole of the same type.**  It has exactly two neighbours in `R + h`, the state with that hole is
optimal, and it has seven neighbours in `A`. -/
theorem Opt.six_two_right (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) {v : V} (hv : v ∈ insert h R)
    (hc : ColOn G ((insert h R).erase v) 2) :
    degIn G (insert h R) v = 2 ∧ Opt G 6 2 U v A ((insert h R).erase v) ∧ degIn G A v = 7 := by
  have h1 := ho.degIn_right_le hv hc
  rw [(ho.six_two hU hΔ hK).2.1] at h1
  have h2 : 2 ≤ degIn G (insert h R) v := by
    by_contra hlt
    exact ho.1.not_colOn_right hU rfl (colOn_of_degIn_lt hc (not_le.mp hlt))
  have heq : degIn G (insert h R) v = 2 := by omega
  have ho' : Opt G 6 2 U v A ((insert h R).erase v) := by
    refine ⟨ho.1.move_right hv hc, fun h' A' R' hf => ?_⟩
    have h0 := ho.2 h' A' R' hf
    have h3 := e2_erase (G := G) hv
    have h4 := e2_insert (G := G) ho.1.notMem_right
    have h5 := (ho.six_two hU hΔ hK).2.1
    omega
  exact ⟨heq, ho', (ho'.six_two hU hΔ hK).1⟩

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
