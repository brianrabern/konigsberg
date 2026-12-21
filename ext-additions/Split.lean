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
* `tight_cycle`, `Opt.six_two_cycle`: there, the hole lies on an odd cycle inside `R + h` that is a
  component of `G[R + h]`, and every vertex of the cycle is the hole of an optimal state with the same `A`.
* `Opt.swap_le`, `Opt.six_two_exchange`: exchanging a vertex of `A` with a vertex of `R`; for a vertex `v`
  with seven neighbours in `A` and a neighbour `u` in `R`, either `A - v + u` is not 6-colourable or `u`
  has at least seven more neighbours in `A` than in `R`.
* `exists_low_double_k4`: the first half of Rabern's theorem at seven colours, by the argument of
  Kostochka, Rabern and Stiebitz: a 7-critical set with all degrees at most seven and no three pairwise
  adjacent vertices of degree seven has an optimal state for the split `3 + 3` whose hole has degree six
  and lies in a 4-clique on each side.
* `exists_low_joined`: the main lemma of Kostochka, Rabern and Stiebitz for the split `3 + 3`: the two
  4-cliques meet in the hole alone and every vertex of degree six in them is adjacent to every other vertex
  of the two.  (What is still missing for Rabern's theorem at seven colours is the last step, which colours
  the seven vertices from lists and identifies two of them.)
* `k7_or_exact_triangle`: with Rabern's theorem at seven colours as a hypothesis (`RabernSeven`, not proved
  here), `G` contains a `K₇` or every optimal `(6, 2)` state has three pairwise adjacent vertices of `A + h`
  with exactly seven neighbours in `A + h` each.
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

theorem Feas.not_colOn_left {n : ℕ} (hU : Crit G n U) (har : a + r = n) (hf : Feas G a r U h A R) :
    ¬ ColOn G (insert h A) a := fun hc => by
  have hc' := colOn_union_add hc hf.2.2.2.2
  rw [hf.left_union, har] at hc'
  exact hU.1 hc'

theorem Feas.not_colOn_right {n : ℕ} (hU : Crit G n U) (har : a + r = n) (hf : Feas G a r U h A R) :
    ¬ ColOn G (insert h R) r := fun hc => by
  have hc' := colOn_union_add hf.2.2.2.1 hc
  rw [hf.union_right, har] at hc'
  exact hU.1 hc'

theorem Feas.le_left {n : ℕ} (hU : Crit G n U) (har : a + r = n) (hf : Feas G a r U h A R) :
    a ≤ degIn G A h := by
  by_contra hlt
  refine hf.not_colOn_left hU har (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_left]
    exact hf.2.2.2.1
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feas.le_right {n : ℕ} (hU : Crit G n U) (har : a + r = n) (hf : Feas G a r U h A R) :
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
theorem Opt.hole_left {n : ℕ} (hU : Crit G n U) (har : a + r = n) (ha : 3 ≤ a)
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

theorem exists_opt {n : ℕ} (hU : Crit G n U) (har : a + r = n) : ∃ h A R, Opt G a r U h A R := by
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

theorem Feas.disj_left (hf : Feas G a r U h A R) : Disjoint (insert h A) R :=
  disjoint_insert_left.mpr ⟨hf.notMem_right, hf.2.2.1⟩

/-- **At an optimal `(6, 2)` state every vertex of `A + h` has at most seven neighbours in `A + h`**,
whether or not it can be made the hole.  (No assumption on cliques.) -/
theorem Opt.six_two_degIn_J_le (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Opt G 6 2 U h A R) {v : V} (hv : v ∈ insert h A) : degIn G (insert h A) v ≤ 7 := by
  have hsum : degIn G (insert h A) v + degIn G R v ≤ G.degree v := by
    rw [← degIn_union ho.1.disj_left]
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

/-- **A tight side at two colours is an odd cycle.**  Suppose `J` is not 2-colourable, `J - h` is, and
every `v` with `J - v` 2-colourable has at most two neighbours in `J`.  Then the vertices `v` with `J - v` 2-colourable form an odd cycle through `h`,
all of whose vertices have exactly two neighbours in `J` (so it is a component of `G[J]`).
(The argument is the one of `tight_clique` in `proofs/k6-free`, with Brooks' theorem at two colours.) -/
theorem tight_cycle {J : Finset V} {h : V} (hh : h ∈ J) (hJ : ¬ ColOn G J 2)
    (hrem : ColOn G (J.erase h) 2)
    (hopt : ∀ v ∈ J, ColOn G (J.erase v) 2 → degIn G J v ≤ 2) :
    ∃ C ⊆ J, h ∈ C ∧ OddCycleOn G C ∧ (∀ v ∈ C, degIn G J v = 2) ∧
      ∀ v ∈ C, ColOn G (J.erase v) 2 := by
  classical
  let C : Finset V := J.filter fun v => ColOn G (J.erase v) 2
  have hCJ : C ⊆ J := filter_subset _ _
  have hmem : ∀ v, v ∈ C ↔ v ∈ J ∧ ColOn G (J.erase v) 2 := fun v => mem_filter
  have hdeg2 : ∀ v ∈ C, degIn G J v = 2 := by
    intro v hv
    obtain ⟨hvJ, hvc⟩ := (hmem v).mp hv
    refine le_antisymm (hopt v hvJ hvc) ?_
    by_contra hlt
    exact hJ (colOn_of_degIn_lt hvc (not_le.mp hlt))
  have hclosed : ∀ v ∈ C, ∀ u ∈ J, G.Adj v u → u ∈ C := by
    intro v hv u hu hvu
    exact (hmem u).mpr ⟨hu, colOn_erase_of_adj hJ ((hmem v).mp hv).2 (hdeg2 v hv).le hu hvu⟩
  have hCnot : ¬ ColOn G C 2 := by
    intro hC
    have hrest : ColOn G (J \ C) 2 := by
      refine hrem.mono ?_
      intro x hx
      obtain ⟨hxJ, hxC⟩ := mem_sdiff.mp hx
      refine mem_erase.mpr ⟨fun e => hxC ?_, hxJ⟩
      rw [e]
      exact (hmem h).mpr ⟨hh, hrem⟩
    have hall := colOn_union_of_no_edges hC hrest
      (fun u hu v hv hvC huv => hvC (hclosed u hu v (mem_sdiff.mp hv).1 huv))
    rw [union_sdiff_of_subset hCJ] at hall
    exact hJ hall
  have hcrit : Crit G 2 C :=
    ⟨hCnot, fun v hv => ((hmem v).mp hv).2.mono (erase_subset_erase v hCJ)⟩
  have hle : ∀ v ∈ C, degIn G C v ≤ 2 := fun v hv => (degIn_mono hCJ v).trans (hdeg2 v hv).le
  have hge : ∀ v ∈ C, 2 ≤ degIn G C v := fun v hv => hcrit.le_degIn hv
  have hodd : OddCycleOn G C := by
    by_contra hO
    by_cases hK : CliqueOn G C
    · obtain ⟨v, hv⟩ := hcrit.nonempty
      have h1 := hK.degIn_add_one hv
      have h2 := hle v hv
      have h3 := hge v hv
      exact hO ⟨⟨1, by omega⟩, by omega, hcrit.connOn,
        fun w hw => le_antisymm (hle w hw) (hge w hw)⟩
    · obtain ⟨c, hc1, hc2⟩ := brooks_set hcrit.connOn (S := range 2) (by simpa using hle) hK hO
      exact hcrit.1 ⟨c, fun v hv => mem_range.mp (hc1 v hv), hc2⟩
  exact ⟨C, hCJ, (hmem h).mpr ⟨hh, hrem⟩, hodd, hdeg2, fun v hv => ((hmem v).mp hv).2⟩

/-- **In a graph with no `K₇` the hole lies on an odd cycle of holes.**  At an optimal `(6, 2)`
state there is an odd cycle `C` through the hole inside `R + h`, a component of `G[R + h]`, and
every vertex of `C` is the hole of an optimal state with the same `A` and has seven neighbours in
`A`. -/
theorem Opt.six_two_cycle (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) :
    ∃ C ⊆ insert h R, h ∈ C ∧ OddCycleOn G C ∧ (∀ v ∈ C, degIn G (insert h R) v = 2) ∧
      ∀ v ∈ C, Opt G 6 2 U v A ((insert h R).erase v) ∧ degIn G A v = 7 := by
  have hd := (ho.six_two hU hΔ hK).2.1
  obtain ⟨C, hCJ, hhC, hodd, hdeg, hrem⟩ := tight_cycle (mem_insert_self h R)
    (ho.1.not_colOn_right hU rfl)
    (by rw [erase_insert ho.1.notMem_right]; exact ho.1.2.2.2.2)
    (fun v hv hc => hd ▸ ho.degIn_right_le hv hc)
  exact ⟨C, hCJ, hhC, hodd, hdeg, fun v hv =>
    (ho.six_two_right hU hΔ hK (hCJ hv) (hrem v hv)).2⟩

/-- Exchanging a vertex `v` of `A` with a vertex `u` of `R`. -/
theorem Feas.swap (hf : Feas G a r U h A R) {v u : V} (hv : v ∈ A) (hu : u ∈ R)
    (hA : ColOn G (insert u (A.erase v)) a) (hR : ColOn G (insert v (R.erase u)) r) :
    Feas G a r U h (insert u (A.erase v)) (insert v (R.erase u)) := by
  have huA : u ∉ A := fun h' => disjoint_left.mp hf.2.2.1 h' hu
  refine ⟨hf.1, ?_, ?_, hA, hR⟩
  · rw [← hf.2.1]
    ext x
    simp only [mem_union, mem_insert, mem_erase]
    constructor
    · rintro ((rfl | ⟨-, hx⟩) | (rfl | ⟨-, hx⟩))
      · exact Or.inr hu
      · exact Or.inl hx
      · exact Or.inl hv
      · exact Or.inr hx
    · rintro (hx | hx)
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inl (Or.inr ⟨hxv, hx⟩)
      · by_cases hxu : x = u
        · exact Or.inl (Or.inl hxu)
        · exact Or.inr (Or.inr ⟨hxu, hx⟩)
  · rw [disjoint_left]
    intro x hx hx'
    rcases mem_insert.mp hx with rfl | hxA
    · rcases mem_insert.mp hx' with rfl | hxR
      · exact huA hv
      · exact (mem_erase.mp hxR).1 rfl
    · rcases mem_insert.mp hx' with rfl | hxR
      · exact (mem_erase.mp hxA).1 rfl
      · exact disjoint_left.mp hf.2.2.1 (mem_erase.mp hxA).2 (mem_erase.mp hxR).2

/-- The edges inside the two sides after exchanging `v ∈ A` with `u ∈ R`. -/
theorem e2_swap {A R : Finset V} {v u : V} (hv : v ∈ A) (hu : u ∈ R) (hvR : v ∉ R) (huA : u ∉ A) :
    (e2 G (insert u (A.erase v)) : ℤ) + (e2 G (insert v (R.erase u)) : ℤ)
        + 2 * (degIn G A v : ℤ) + 2 * (degIn G R u : ℤ) + (if G.Adj u v then 4 else 0)
      = (e2 G A : ℤ) + (e2 G R : ℤ) + 2 * (degIn G A u : ℤ) + 2 * (degIn G R v : ℤ) := by
  have huA' : u ∉ A.erase v := fun h => huA (mem_erase.mp h).2
  have hvR' : v ∉ R.erase u := fun h => hvR (mem_erase.mp h).2
  have a1 := e2_insert (G := G) huA'
  have a2 := e2_erase (G := G) hv
  have a3 : degIn G (insert v (A.erase v)) u
      = degIn G (A.erase v) u + if G.Adj u v then 1 else 0 :=
    degIn_insert_of_notMem (notMem_erase v A)
  rw [insert_erase hv] at a3
  have r1 := e2_insert (G := G) hvR'
  have r2 := e2_erase (G := G) hu
  have r3 : degIn G (insert u (R.erase u)) v
      = degIn G (R.erase u) v + if G.Adj v u then 1 else 0 :=
    degIn_insert_of_notMem (notMem_erase u R)
  rw [insert_erase hu] at r3
  by_cases hadj : G.Adj u v
  · have hadj' : G.Adj v u := hadj.symm
    simp only [hadj, ↓reduceIte] at a3 ⊢
    simp only [hadj', ↓reduceIte] at r3
    omega
  · have hadj' : ¬ G.Adj v u := fun h => hadj h.symm
    simp only [hadj, ↓reduceIte] at a3 ⊢
    simp only [hadj', ↓reduceIte] at r3
    omega

/-- At an optimum, an exchange that keeps both sides colourable does not lower the cost. -/
theorem Opt.swap_le (ho : Opt G a r U h A R) {v u : V} (hv : v ∈ A) (hu : u ∈ R)
    (hA : ColOn G (insert u (A.erase v)) a) (hR : ColOn G (insert v (R.erase u)) r) :
    degIn G A v + degIn G R u + (if G.Adj u v then 2 else 0) ≤ degIn G A u + degIn G R v := by
  have hvR : v ∉ R := disjoint_left.mp ho.1.2.2.1 hv
  have huA : u ∉ A := fun h' => disjoint_left.mp ho.1.2.2.1 h' hu
  have h1 := ho.2 _ _ _ (ho.1.swap hv hu hA hR)
  have h2 := e2_swap (G := G) hv hu hvR huA
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte] at h2 ⊢
    omega
  · simp only [hadj, ↓reduceIte] at h2 ⊢
    omega

/-- **The neighbours in `R` of a vertex with seven neighbours in `A`.**  At an optimal `(6, 2)`
state let `v ∈ A` have seven neighbours in `A` and two in `R`, and let `u ∈ R` be one of the two.
If `A - v + u` is 6-colourable, then `u` has at least seven more neighbours in `A` than in `R`. -/
theorem Opt.six_two_exchange (ho : Opt G 6 2 U h A R) {v u : V} (hv : v ∈ A) (hu : u ∈ R)
    (hadj : G.Adj u v) (h7 : degIn G A v = 7) (h2 : degIn G R v = 2)
    (hA : ColOn G (insert u (A.erase v)) 6) : 7 + degIn G R u ≤ degIn G A u := by
  have hvR : v ∉ R := disjoint_left.mp ho.1.2.2.1 hv
  have hR : ColOn G (insert v (R.erase u)) 2 := by
    have hlt : degIn G (insert v (R.erase u)) v < 2 := by
      rw [degIn_insert_self]
      have h3 : degIn G (insert u (R.erase u)) v
          = degIn G (R.erase u) v + if G.Adj v u then 1 else 0 :=
        degIn_insert_of_notMem (notMem_erase u R)
      rw [insert_erase hu] at h3
      simp only [hadj.symm, ↓reduceIte] at h3
      omega
    refine colOn_of_degIn_lt (v := v) ?_ hlt
    rw [erase_insert (fun hm => hvR (mem_erase.mp hm).2)]
    exact ho.1.2.2.2.2.mono (erase_subset u R)
  have h := ho.swap_le hv hu hA hR
  simp only [hadj, ↓reduceIte] at h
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

/-! ### Towards Rabern's theorem at seven colours: the first half

The argument of Kostochka, Rabern and Stiebitz (*Graphs with chromatic number close to maximum
degree*) for a 7-critical set `F` with all degrees at most seven and no three pairwise adjacent
vertices of degree seven starts with a state for the split `3 + 3` of `F` whose hole has degree six
and lies in a 4-clique on each side.  That first half is proved here.  The second half (the two
cliques are joined, so `F` is a `K₇`) is not. -/

/-- A state with the sides exchanged. -/
theorem Feas.symm (hf : Feas G a r U h A R) : Feas G r a U h R A :=
  ⟨hf.1, by rw [union_comm]; exact hf.2.1, hf.2.2.1.symm, hf.2.2.2.2, hf.2.2.2.1⟩

theorem Opt.symm (ho : Opt G a r U h A R) : Opt G r a U h R A :=
  ⟨ho.1.symm, fun h' A' R' hf => by
    have := ho.2 h' R' A' hf.symm
    omega⟩

/-- The neighbours of the hole are those in `A` and those in `R`. -/
theorem Feas.degIn_hole (hf : Feas G a r U h A R) :
    degIn G U h = degIn G A h + degIn G R h := by
  have hu := degIn_union (G := G) hf.2.2.1 h
  rw [hf.2.1, degIn_erase_self] at hu
  exact hu

/-- **A tight side with three colours.**  If the hole has exactly three neighbours in `A`, it lies
in a 4-clique inside `A + h` whose vertices have no further neighbour in `A + h`, and every vertex
of that clique is the hole of an optimal state with the same `R`. -/
theorem tight_k4 {n : ℕ} (hU : Crit G n U) (har : 3 + r = n) (ho : Opt G 3 r U h A R)
    (h3 : degIn G A h = 3) :
    ∃ Q ⊆ insert h A, h ∈ Q ∧ G.IsNClique 4 Q ∧ (∀ v ∈ Q, degIn G (insert h A) v = 3) ∧
      ∀ v ∈ Q, Opt G 3 r U v ((insert h A).erase v) R := by
  have hA : ColOn G A 3 := ho.1.2.2.2.1
  obtain ⟨Q, hQJ, hhQ, hQ, hdeg⟩ := tight_clique (k := 3) le_rfl (mem_insert_self h A)
    (ho.1.not_colOn_left hU har)
    (by rw [erase_insert ho.1.notMem_left]; exact hA)
    (by rw [degIn_insert_self]; exact h3)
    (fun v hv hc => h3 ▸ ho.degIn_left_le hv hc)
  refine ⟨Q, hQJ, hhQ, hQ, hdeg, fun v hv => ?_⟩
  have hvJ := hQJ hv
  have hnb : ∀ u ∈ Q, ∀ w ∈ insert h A, G.Adj u w → w ∈ Q := by
    intro u hu w hw huw
    have hsub : Q.erase u ⊆ anchors G (insert h A) u := by
      intro z hz
      obtain ⟨hzu, hzQ⟩ := mem_erase.mp hz
      exact mem_anchors.mpr ⟨hQJ hzQ, hQ.1 (mem_coe.mpr hu) (mem_coe.mpr hzQ) (Ne.symm hzu)⟩
    have hcard : (anchors G (insert h A) u).card ≤ (Q.erase u).card := by
      have hd := hdeg u hu
      unfold degIn at hd
      have hq := hQ.2
      have he := card_erase_of_mem hu
      omega
    have heq := eq_of_subset_of_card_le hsub hcard
    have hwa : w ∈ anchors G (insert h A) u := mem_anchors.mpr ⟨hw, huw⟩
    rw [← heq] at hwa
    exact (mem_erase.mp hwa).2
  have hc : ColOn G ((insert h A).erase v) 3 := by
    have hset : (insert h A).erase v = Q.erase v ∪ (insert h A \ Q) := by
      ext x
      simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hxv, hxJ⟩
        by_cases hxQ : x ∈ Q
        · exact Or.inl ⟨hxv, hxQ⟩
        · exact Or.inr ⟨hxJ, hxQ⟩
      · rintro (⟨hxv, hxQ⟩ | ⟨hxJ, hxQ⟩)
        · exact ⟨hxv, hQJ hxQ⟩
        · exact ⟨fun e => hxQ (by rw [e]; exact hv), hxJ⟩
    rw [hset]
    have h1 : ColOn G (Q.erase v) 3 := by
      refine colOn_of_card_le ?_
      have hq := hQ.2
      have he := card_erase_of_mem hv
      omega
    have h2 : ColOn G (insert h A \ Q) 3 := by
      refine hA.mono ?_
      intro x hx
      obtain ⟨hxJ, hxQ⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hxJ with e | hxA
      · exact absurd (by rw [e]; exact hhQ) hxQ
      · exact hxA
    exact colOn_union_of_no_edges h1 h2
      (fun u hu w hw _ huw =>
        (mem_sdiff.mp hw).2 (hnb u (mem_erase.mp hu).2 w (mem_sdiff.mp hw).1 huw))
  refine ⟨ho.1.move_left hvJ hc, fun h' A' R' hf => ?_⟩
  have h0 := ho.2 h' A' R' hf
  have ha1 := e2_erase (G := G) hvJ
  have ha2 := e2_insert (G := G) ho.1.notMem_left
  have ha3 := hdeg v hv
  omega

/-- From a state for the split `3 + 3` whose hole is tight on the first side: a state whose hole
has degree six and lies in a 4-clique on each side. -/
theorem low_double_k4_of_tight {F : Finset V} (hF : Crit G 6 F)
    (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {x : V} {X1 X2 : Finset V} (ho : Opt G 3 3 F x X1 X2) (h3 : degIn G X1 x = 3) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G 3 3 F y Y1 Y2 ∧ degIn G F y = 6 ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique 4 Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = 3) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique 4 Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = 3) := by
  obtain ⟨Q, hQJ, -, hQ, hdeg, hopt⟩ := tight_k4 hF rfl ho h3
  have hQF : Q ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left X2 (hQJ hw)
  obtain ⟨v, hvQ, hv6⟩ : ∃ v ∈ Q, degIn G F v = 6 := by
    by_contra hno
    push Not at hno
    have h7 : ∀ v ∈ Q, degIn G F v = 7 := by
      intro v hv
      have a1 := hΔ v (hQF hv)
      have a2 := hF.le_degIn (hQF hv)
      have a3 := hno v hv
      omega
    obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ :=
      Finset.two_lt_card_iff.mp (by rw [hQ.2]; norm_num)
    exact hT p (hQF hp) q (hQF hq) s (hQF hs) (hQ.1 (mem_coe.mpr hp) (mem_coe.mpr hq) hpq)
      (hQ.1 (mem_coe.mpr hq) (mem_coe.mpr hs) hqs) (hQ.1 (mem_coe.mpr hp) (mem_coe.mpr hs) hps)
      (h7 p hp) (h7 q hq) (h7 s hs)
  have hov := hopt v hvQ
  have hdv : degIn G ((insert x X1).erase v) v = 3 := by
    rw [degIn_erase_self]
    exact hdeg v hvQ
  have hsum := hov.1.degIn_hole
  have h3' : degIn G X2 v = 3 := by
    have a1 := hov.1.le_right hF rfl
    omega
  obtain ⟨Q2, hQ2J, hvQ2, hQ2, hdeg2, -⟩ := tight_k4 hF rfl hov.symm h3'
  refine ⟨v, (insert x X1).erase v, X2, hov, hv6, ⟨Q, ?_, hvQ, hQ, ?_⟩,
    ⟨Q2, hQ2J, hvQ2, hQ2, hdeg2⟩⟩
  · rw [insert_erase (hQJ hvQ)]
    exact hQJ
  · rw [insert_erase (hQJ hvQ)]
    exact hdeg

/-- **The first half of Rabern's theorem at seven colours.**  Let `F` be 7-critical with all degrees
at most seven and no three pairwise adjacent vertices of degree seven.  Then some optimal state for
the split `3 + 3` of `F` has a hole of degree six that lies in a 4-clique inside each side, and
the vertices of each clique have no further neighbour on their side. -/
theorem exists_low_double_k4 {F : Finset V} (hF : Crit G 6 F)
    (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G 3 3 F y Y1 Y2 ∧ degIn G F y = 6 ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique 4 Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = 3) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique 4 Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = 3) := by
  obtain ⟨x, X1, X2, ho⟩ := exists_opt (a := 3) (r := 3) hF rfl
  have h1 := ho.1.le_left hF rfl
  have h2 := ho.1.le_right hF rfl
  have hsum := ho.1.degIn_hole
  have h7 := hΔ x ho.1.1
  rcases Nat.lt_or_ge 3 (degIn G X1 x) with hgt | hle
  · have h3 : degIn G X2 x = 3 := by omega
    obtain ⟨y, Y1, Y2, hoy, h6, c1, c2⟩ := low_double_k4_of_tight hF hΔ hT ho.symm h3
    exact ⟨y, Y2, Y1, hoy.symm, h6, c2, c1⟩
  · have h3 : degIn G X1 x = 3 := by omega
    exact low_double_k4_of_tight hF hΔ hT ho h3

/-! ### Towards Rabern's theorem at seven colours: the two cliques are joined at the low vertices

The main lemma of Kostochka, Rabern and Stiebitz for the split `3 + 3`.  A walk of low holes
starts at the hole, steps into one of its two triangles, and from then on always steps into the
triangle on the side it did not come from.  The record `Trail` says what the walk has left behind;
`trail_step` shows that the next triangle is new, so the walk never ends, which is impossible in a
finite set.  Hence a low vertex of one clique has a neighbour in the other, and then it is joined
to all of it. -/

/-- A 4-clique whose vertices have three neighbours in `J` has no further neighbour in `J`. -/
theorem closed_of_k4 {J Q : Finset V} (hQJ : Q ⊆ J) (hQ : G.IsNClique 4 Q)
    (hdeg : ∀ v ∈ Q, degIn G J v = 3) {u w : V} (hu : u ∈ Q) (hw : w ∈ J) (huw : G.Adj u w) :
    w ∈ Q := by
  have hsub : Q.erase u ⊆ anchors G J u := by
    intro z hz
    obtain ⟨hzu, hzQ⟩ := mem_erase.mp hz
    exact mem_anchors.mpr ⟨hQJ hzQ, hQ.1 (mem_coe.mpr hu) (mem_coe.mpr hzQ) (Ne.symm hzu)⟩
  have hcard : (anchors G J u).card ≤ (Q.erase u).card := by
    have hd := hdeg u hu
    unfold degIn at hd
    have hq := hQ.2
    have he := card_erase_of_mem hu
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  have hwa : w ∈ anchors G J u := mem_anchors.mpr ⟨hw, huw⟩
  rw [← heq] at hwa
  exact (mem_erase.mp hwa).2

/-- A 4-clique of `F` has a vertex of degree six other than any given one of its vertices. -/
theorem exists_low_of_k4 {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {Q : Finset V} (hQF : Q ⊆ F) (hQ : G.IsNClique 4 Q) {g : V} (hg : g ∈ Q) :
    ∃ v ∈ Q, v ≠ g ∧ degIn G F v = 6 := by
  by_contra hno
  have h7 : ∀ v ∈ Q.erase g, degIn G F v = 7 := by
    intro v hv
    obtain ⟨hvg, hvQ⟩ := mem_erase.mp hv
    have a1 := hΔ v (hQF hvQ)
    have a2 := hF.le_degIn (hQF hvQ)
    have a3 : degIn G F v ≠ 6 := fun h6 => hno ⟨v, hvQ, hvg, h6⟩
    omega
  have hcard : 2 < (Q.erase g).card := by
    have e1 := card_erase_of_mem hg
    have e3 := hQ.2
    omega
  obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ := Finset.two_lt_card_iff.mp hcard
  have hpQ := (mem_erase.mp hp).2
  have hqQ := (mem_erase.mp hq).2
  have hsQ := (mem_erase.mp hs).2
  exact hT p (hQF hpQ) q (hQF hqQ) s (hQF hsQ) (hQ.1 (mem_coe.mpr hpQ) (mem_coe.mpr hqQ) hpq)
    (hQ.1 (mem_coe.mpr hqQ) (mem_coe.mpr hsQ) hqs) (hQ.1 (mem_coe.mpr hpQ) (mem_coe.mpr hsQ) hps)
    (h7 p hp) (h7 q hq) (h7 s hs)

/-- What a walk of low holes has left behind.  The current state is `(g; X, W)`: the walk came from
`W` and goes on into `X`.  `S` holds the vertices visited so far (the hole excepted), `P` the earlier
holes, `T2` the triangle of the first hole `y` on the side the walk did not enter. -/
structure Trail (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (y : V) (T2 : Finset V)
    (g : V) (X W S P : Finset V) : Prop where
  opt : Opt G 3 3 F g X W
  low : degIn G F g = 6
  fresh : g ∉ S
  sub : S ⊆ X ∪ W
  past : P ⊆ S
  closedX : ∀ s ∈ S, s ∈ X → ∀ x ∈ X, G.Adj s x → x ∈ S
  closedW : ∀ s ∈ S, s ∈ W → ∀ x ∈ W, G.Adj s x → x ∈ S
  nbr : ∀ p ∈ P, ∀ x ∈ F, G.Adj p x → x ∈ S ∨ x = g
  anchor : ∀ s ∈ S, s ∈ T2 ∨ ∃ p ∈ P, (p = s ∨ G.Adj s p) ∧ ((s ∈ X ∧ p ∈ X) ∨ (s ∈ W ∧ p ∈ W))
  nonadj : ∀ p ∈ P, p ∈ X → ¬ G.Adj g p
  side : (T2 ⊆ X ∧ y ∈ W) ∨ (T2 ⊆ W ∧ y ∈ X)
  startS : T2 ⊆ S
  yS : y ∈ S
  back : ∀ x ∈ W, G.Adj g x → x ∈ S

/-- **One step of the walk.**  The triangle of the hole on the side ahead is disjoint from everything
visited, and a low vertex of it is the next hole. -/
theorem trail_step {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = 6)
    (hstat : ∀ c ∈ T2, degIn G F c = 6 → ∀ z ∈ T1, ¬ G.Adj c z)
    {g : V} {X W S P : Finset V} (tr : Trail G F y T2 g X W S P) :
    ∃ (g' : V) (X' W' S' P' : Finset V), Trail G F y T2 g' X' W' S' P' ∧ S.card < S'.card := by
  have ho := tr.opt
  have hdisj : ∀ x, x ∈ X → x ∈ W → False := fun x hx hw =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx hw
  have hgX : g ∉ X := ho.1.notMem_left
  have hgW : g ∉ W := ho.1.notMem_right
  have h1 := ho.1.le_left hF rfl
  have h2 := ho.1.le_right hF rfl
  have hsum := ho.1.degIn_hole
  have hlow := tr.low
  have h3 : degIn G X g = 3 := by omega
  obtain ⟨Q, hQJ, hgQ, hQ, hdeg, hopt⟩ := tight_k4 hF rfl ho h3
  have hQF : Q ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left W (hQJ hw)
  have hWF : W ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_right (insert g X) hw
  have hcl : ∀ u ∈ Q, ∀ w ∈ insert g X, G.Adj u w → w ∈ Q := fun u hu w hw huw =>
    closed_of_k4 hQJ hQ hdeg hu hw huw
  have hFmem : ∀ x ∈ F, x ∈ insert g X ∨ x ∈ W := fun x hx => by
    rw [← ho.1.left_union] at hx
    exact mem_union.mp hx
  -- the triangle ahead is new
  have hfresh : ∀ s ∈ Q, s ≠ g → s ∉ S := by
    intro s hsQ hsg hsS
    have hsX : s ∈ X := (mem_insert.mp (hQJ hsQ)).resolve_left hsg
    rcases tr.anchor s hsS with hsT2 | ⟨p, hpP, hps, hside⟩
    · rcases tr.side with ⟨hT2X, hyW⟩ | ⟨hT2W, -⟩
      · obtain ⟨c, hcT2, hc6⟩ := hT2low
        have hcQ : c ∈ Q := by
          by_cases hcs : c = s
          · rw [hcs]; exact hsQ
          · exact hcl s hsQ c (mem_insert_of_mem (hT2X hcT2)) (hT2c s hsT2 c hcT2 (Ne.symm hcs))
        have hoc := hopt c hcQ
        have hdc : degIn G ((insert g X).erase c) c = 3 := by
          rw [degIn_erase_self]; exact hdeg c hcQ
        have hsumc := hoc.1.degIn_hole
        have hWc : degIn G W c = 3 := by omega
        obtain ⟨Q', hQ'J, hcQ', hQ', hdeg', -⟩ := tight_k4 hF rfl hoc.symm hWc
        have hyc : y ≠ c := fun e => hdisj c (hT2X hcT2) (by rw [← e]; exact hyW)
        have hyQ' : y ∈ Q' :=
          closed_of_k4 hQ'J hQ' hdeg' hcQ' (mem_insert_of_mem hyW) (hT2y c hcT2).symm
        obtain ⟨z, hzQ', hzc, hzy⟩ : ∃ z ∈ Q', z ≠ c ∧ z ≠ y := by
          have hpos : 0 < ((Q'.erase c).erase y).card := by
            have ea := card_erase_of_mem hcQ'
            have eb := card_erase_of_mem (mem_erase.mpr ⟨hyc, hyQ'⟩)
            have ec := hQ'.2
            omega
          obtain ⟨z, hz⟩ := card_pos.mp hpos
          have hz1 := mem_erase.mp hz
          have hz2 := mem_erase.mp hz1.2
          exact ⟨z, hz2.2, hz2.1, hz1.1⟩
        have hzW : z ∈ W := (mem_insert.mp (hQ'J hzQ')).resolve_left hzc
        have hyz : G.Adj y z := hQ'.1 (mem_coe.mpr hyQ') (mem_coe.mpr hzQ') (Ne.symm hzy)
        have hcz : G.Adj c z := hQ'.1 (mem_coe.mpr hcQ') (mem_coe.mpr hzQ') (Ne.symm hzc)
        rcases hyN z (hWF hzW) hyz with hz1 | hz2
        · exact hstat c hcT2 hc6 z hz1 hcz
        · exact hdisj z (hT2X hz2) hzW
      · exact hdisj s hsX (hT2W hsT2)
    · rcases hside with ⟨-, hpX⟩ | ⟨hsW, -⟩
      · have hpQ : p ∈ Q := by
          rcases hps with e | hadj
          · rw [e]; exact hsQ
          · exact hcl s hsQ p (mem_insert_of_mem hpX) hadj
        have hgp : g ≠ p := fun e => hgX (by rw [e]; exact hpX)
        exact tr.nonadj p hpP hpX (hQ.1 (mem_coe.mpr hgQ) (mem_coe.mpr hpQ) hgp)
      · exact hdisj s hsX hsW
  obtain ⟨g', hg'Q, hg'g, hg'6⟩ := exists_low_of_k4 hF hΔ hT hQF hQ hgQ
  have hg'S : g' ∉ S := hfresh g' hg'Q hg'g
  have hog' := hopt g' hg'Q
  have hgg' : g ≠ g' := Ne.symm hg'g
  have hgS' : g ∈ S ∪ Q.erase g' := mem_union_right S (mem_erase.mpr ⟨hgg', hgQ⟩)
  refine ⟨g', W, (insert g X).erase g', S ∪ Q.erase g', insert g P, ?_, ?_⟩
  · refine ⟨hog'.symm, hg'6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hm
      rcases mem_union.mp hm with hm | hm
      · exact hg'S hm
      · exact (mem_erase.mp hm).1 rfl
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · have hsne : s ≠ g' := fun e => hg'S (by rw [← e]; exact hs)
        rcases mem_union.mp (tr.sub hs) with hx | hw
        · exact mem_union_right _ (mem_erase.mpr ⟨hsne, mem_insert_of_mem hx⟩)
        · exact mem_union_left _ hw
      · obtain ⟨hsne, hsQ⟩ := mem_erase.mp hs
        exact mem_union_right _ (mem_erase.mpr ⟨hsne, hQJ hsQ⟩)
    · intro p hp
      rcases mem_insert.mp hp with e | hp
      · rw [e]; exact hgS'
      · exact mem_union_left _ (tr.past hp)
    · intro s hs hsW x hxW hadj
      rcases mem_union.mp hs with hs | hs
      · exact mem_union_left _ (tr.closedW s hs hsW x hxW hadj)
      · exfalso
        rcases mem_insert.mp (hQJ (mem_erase.mp hs).2) with e | hsX
        · exact hgW (by rw [← e]; exact hsW)
        · exact hdisj s hsX hsW
    · intro s hs hsW' x hxW' hadj
      obtain ⟨hxne, hxJ⟩ := mem_erase.mp hxW'
      rcases mem_union.mp hs with hs | hs
      · have hsg : s ≠ g := fun e => tr.fresh (by rw [← e]; exact hs)
        have hsX : s ∈ X := (mem_insert.mp (mem_erase.mp hsW').2).resolve_left hsg
        rcases mem_insert.mp hxJ with e | hxX
        · rw [e]; exact hgS'
        · exact mem_union_left _ (tr.closedX s hs hsX x hxX hadj)
      · exact mem_union_right _ (mem_erase.mpr ⟨hxne, hcl s (mem_erase.mp hs).2 x hxJ hadj⟩)
    · intro p hp x hxF hadj
      rcases mem_insert.mp hp with e | hp
      · rw [e] at hadj
        by_cases hxg' : x = g'
        · exact Or.inr hxg'
        · left
          rcases hFmem x hxF with hxJ | hxW
          · exact mem_union_right _ (mem_erase.mpr ⟨hxg', hcl g hgQ x hxJ hadj⟩)
          · exact mem_union_left _ (tr.back x hxW hadj)
      · rcases tr.nbr p hp x hxF hadj with hxS | e
        · exact Or.inl (mem_union_left _ hxS)
        · left
          rw [e]; exact hgS'
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · rcases tr.anchor s hs with hT2 | ⟨p, hpP, hps, hside⟩
        · exact Or.inl hT2
        · refine Or.inr ⟨p, mem_insert_of_mem hpP, hps, ?_⟩
          have hsne : s ≠ g' := fun e => hg'S (by rw [← e]; exact hs)
          have hpne : p ≠ g' := fun e => hg'S (by rw [← e]; exact tr.past hpP)
          rcases hside with ⟨hsX, hpX⟩ | ⟨hsW, hpW⟩
          · exact Or.inr ⟨mem_erase.mpr ⟨hsne, mem_insert_of_mem hsX⟩,
              mem_erase.mpr ⟨hpne, mem_insert_of_mem hpX⟩⟩
          · exact Or.inl ⟨hsW, hpW⟩
      · obtain ⟨hsne, hsQ⟩ := mem_erase.mp hs
        refine Or.inr ⟨g, mem_insert_self g P, ?_, Or.inr ⟨mem_erase.mpr ⟨hsne, hQJ hsQ⟩,
          mem_erase.mpr ⟨hgg', mem_insert_self g X⟩⟩⟩
        by_cases hsg : g = s
        · exact Or.inl hsg
        · exact Or.inr (hQ.1 (mem_coe.mpr hsQ) (mem_coe.mpr hgQ) (Ne.symm hsg))
    · intro p hp hpW hadj
      rcases mem_insert.mp hp with e | hp
      · exact hgW (by rw [← e]; exact hpW)
      · rcases tr.nbr p hp g' (hQF hg'Q) hadj.symm with h' | h'
        · exact hg'S h'
        · exact hg'g h'
    · have hyne : y ≠ g' := fun e => hg'S (by rw [← e]; exact tr.yS)
      rcases tr.side with ⟨hT2X, hyW⟩ | ⟨hT2W, hyX⟩
      · exact Or.inr ⟨fun c hc => mem_erase.mpr
          ⟨fun e => hg'S (by rw [← e]; exact tr.startS hc), mem_insert_of_mem (hT2X hc)⟩, hyW⟩
      · exact Or.inl ⟨hT2W, mem_erase.mpr ⟨hyne, mem_insert_of_mem hyX⟩⟩
    · exact fun c hc => mem_union_left _ (tr.startS hc)
    · exact mem_union_left _ tr.yS
    · intro x hxW' hadj
      obtain ⟨hxne, hxJ⟩ := mem_erase.mp hxW'
      exact mem_union_right _ (mem_erase.mpr ⟨hxne, hcl g' hg'Q x hxJ hadj⟩)
  · exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr ⟨g, hgS', tr.fresh⟩)

/-- The walk cannot go on for ever. -/
theorem trail_false {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = 6)
    (hstat : ∀ c ∈ T2, degIn G F c = 6 → ∀ z ∈ T1, ¬ G.Adj c z) :
    ∀ (n : ℕ) (g : V) (X W S P : Finset V), Trail G F y T2 g X W S P →
      F.card ≤ S.card + n → False := by
  intro n
  induction n with
  | zero =>
    intro g X W S P tr hle
    have hsub : S ⊆ F.erase g := fun s hs => by
      have hm := tr.sub hs
      rwa [tr.opt.1.2.1] at hm
    have e1 := card_le_card hsub
    have e3 := card_erase_of_mem tr.opt.1.1
    have e4 : 0 < F.card := card_pos.mpr ⟨g, tr.opt.1.1⟩
    omega
  | succ n ih =>
    intro g X W S P tr hle
    obtain ⟨g', X', W', S', P', tr', hlt⟩ := trail_step hF hΔ hT hyN hT2y hT2c hT2low hstat tr
    exact ih g' X' W' S' P' tr' (by omega)

/-- A low neighbour of a low hole has a neighbour among the hole's neighbours on the other side. -/
theorem low_has_nbr {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Y1 Y2 : Finset V} (ho : Opt G 3 3 F y Y1 Y2) (hy : degIn G F y = 6)
    {b : V} (hb : b ∈ Y1) (hyb : G.Adj y b) (hb6 : degIn G F b = 6) :
    ∃ t ∈ Y2, G.Adj y t ∧ G.Adj b t := by
  by_contra hbad
  have hbad' : ∀ t ∈ Y2, G.Adj y t → ¬ G.Adj b t := fun t ht hyt hbt => hbad ⟨t, ht, hyt, hbt⟩
  have hdisj : ∀ x, x ∈ Y1 → x ∈ Y2 → False := fun x hx1 hx2 =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx1 hx2
  have hy1 : y ∉ Y1 := ho.1.notMem_left
  have hy2 : y ∉ Y2 := ho.1.notMem_right
  have d1 := ho.1.le_left hF rfl
  have d2 := ho.1.le_right hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = 3 := by omega
  have h32 : degIn G Y2 y = 3 := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4 hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, hopt2⟩ := tight_k4 hF rfl ho.symm h32
  have hbQ1 : b ∈ Q1 := closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 (mem_insert_of_mem hb) hyb
  have hby : b ≠ y := fun e => hy1 (by rw [← e]; exact hb)
  have hY2F : Y2 ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_right (insert y Y1) hw
  have hQ2F : Q2 ⊆ F := fun w hw => by
    rcases mem_insert.mp (hQ2J hw) with e | hw2
    · rw [e]; exact ho.1.1
    · exact hY2F hw2
  have hT2Y2 : ∀ c ∈ Q2.erase y, c ∈ Y2 := fun c hc =>
    (mem_insert.mp (hQ2J (mem_erase.mp hc).2)).resolve_left (mem_erase.mp hc).1
  have hT1Y1 : ∀ z ∈ Q1.erase y, z ∈ Y1 := fun z hz =>
    (mem_insert.mp (hQ1J (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  have hyN : ∀ x ∈ F, G.Adj y x → x ∈ Q1.erase y ∨ x ∈ Q2.erase y := by
    intro x hxF hyx
    have hxy : x ≠ y := (G.ne_of_adj hyx).symm
    rw [← ho.1.left_union] at hxF
    rcases mem_union.mp hxF with hx1 | hx2
    · exact Or.inl (mem_erase.mpr ⟨hxy, closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 hx1 hyx⟩)
    · exact Or.inr (mem_erase.mpr
        ⟨hxy, closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem hx2) hyx⟩)
  have hT2y : ∀ c ∈ Q2.erase y, G.Adj y c := fun c hc =>
    hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr (mem_erase.mp hc).2) (Ne.symm (mem_erase.mp hc).1)
  have hT2c : ∀ c ∈ Q2.erase y, ∀ d ∈ Q2.erase y, c ≠ d → G.Adj c d := fun c hc d hd hcd =>
    hQ2.1 (mem_coe.mpr (mem_erase.mp hc).2) (mem_coe.mpr (mem_erase.mp hd).2) hcd
  have hT2low : ∃ c ∈ Q2.erase y, degIn G F c = 6 := by
    obtain ⟨c, hcQ, hcy, hc6⟩ := exists_low_of_k4 hF hΔ hT hQ2F hQ2 hyQ2
    exact ⟨c, mem_erase.mpr ⟨hcy, hcQ⟩, hc6⟩
  have hstat : ∀ c ∈ Q2.erase y, degIn G F c = 6 → ∀ z ∈ Q1.erase y, ¬ G.Adj c z := by
    intro c hc hc6 z hz hcz
    obtain ⟨hcy, hcQ2⟩ := mem_erase.mp hc
    obtain ⟨hzy, hzQ1⟩ := mem_erase.mp hz
    have hcY2 := hT2Y2 c hc
    have hzY1 := hT1Y1 z hz
    have hoc := hopt2 c hcQ2
    have hdc : degIn G ((insert y Y2).erase c) c = 3 := by
      rw [degIn_erase_self]; exact hdeg2 c hcQ2
    have hsumc := hoc.1.degIn_hole
    have h3c : degIn G Y1 c = 3 := by omega
    obtain ⟨Qc, hQcJ, hcQc, hQc, hdegc, -⟩ := tight_k4 hF rfl hoc.symm h3c
    have hzQc : z ∈ Qc := closed_of_k4 hQcJ hQc hdegc hcQc (mem_insert_of_mem hzY1) hcz
    have hbQc : b ∈ Qc := by
      by_cases hzb : z = b
      · rw [← hzb]; exact hzQc
      · exact closed_of_k4 hQcJ hQc hdegc hzQc (mem_insert_of_mem hb)
          (hQ1.1 (mem_coe.mpr hzQ1) (mem_coe.mpr hbQ1) hzb)
    have hbc : b ≠ c := fun e => hdisj b hb (by rw [e]; exact hcY2)
    exact hbad' c hcY2 (hT2y c hc) (hQc.1 (mem_coe.mpr hbQc) (mem_coe.mpr hcQc) hbc)
  have hob := hopt1 b hbQ1
  have hbT2 : b ∉ Q2.erase y := fun hm => hdisj b hb (hT2Y2 b hm)
  have hyS : y ∈ Q2.erase y ∪ Q1.erase b :=
    mem_union_right _ (mem_erase.mpr ⟨Ne.symm hby, hyQ1⟩)
  have tr : Trail G F y (Q2.erase y) b Y2 ((insert y Y1).erase b)
      (Q2.erase y ∪ Q1.erase b) {y} := by
    refine ⟨hob.symm, hb6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hm
      rcases mem_union.mp hm with hm | hm
      · exact hbT2 hm
      · exact (mem_erase.mp hm).1 rfl
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · exact mem_union_left _ (hT2Y2 s hs)
      · exact mem_union_right _ (mem_erase.mpr ⟨(mem_erase.mp hs).1, hQ1J (mem_erase.mp hs).2⟩)
    · intro p hp
      rw [mem_singleton.mp hp]; exact hyS
    · intro s hs hsY2 x hxY2 hadj
      rcases mem_union.mp hs with hs | hs
      · refine mem_union_left _ (mem_erase.mpr ⟨fun e => hy2 (by rw [← e]; exact hxY2), ?_⟩)
        exact closed_of_k4 hQ2J hQ2 hdeg2 (mem_erase.mp hs).2 (mem_insert_of_mem hxY2) hadj
      · exfalso
        rcases mem_insert.mp (hQ1J (mem_erase.mp hs).2) with e | hs1
        · exact hy2 (by rw [← e]; exact hsY2)
        · exact hdisj s hs1 hsY2
    · intro s hs hsW x hxW hadj
      obtain ⟨hxb, hxJ⟩ := mem_erase.mp hxW
      rcases mem_union.mp hs with hs | hs
      · exfalso
        rcases mem_insert.mp (mem_erase.mp hsW).2 with e | hs1
        · exact (mem_erase.mp hs).1 e
        · exact hdisj s hs1 (hT2Y2 s hs)
      · exact mem_union_right _ (mem_erase.mpr
          ⟨hxb, closed_of_k4 hQ1J hQ1 hdeg1 (mem_erase.mp hs).2 hxJ hadj⟩)
    · intro p hp x hxF hadj
      rw [mem_singleton.mp hp] at hadj
      by_cases hxb : x = b
      · exact Or.inr hxb
      · rcases hyN x hxF hadj with hx1 | hx2
        · exact Or.inl (mem_union_right _ (mem_erase.mpr ⟨hxb, (mem_erase.mp hx1).2⟩))
        · exact Or.inl (mem_union_left _ hx2)
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · exact Or.inl hs
      · obtain ⟨hsb, hsQ1⟩ := mem_erase.mp hs
        refine Or.inr ⟨y, mem_singleton_self y, ?_, Or.inr ⟨mem_erase.mpr ⟨hsb, hQ1J hsQ1⟩,
          mem_erase.mpr ⟨Ne.symm hby, mem_insert_self y Y1⟩⟩⟩
        by_cases hys : y = s
        · exact Or.inl hys
        · exact Or.inr (hQ1.1 (mem_coe.mpr hsQ1) (mem_coe.mpr hyQ1) (Ne.symm hys))
    · intro p hp hpY2 _
      exact hy2 (by rw [← mem_singleton.mp hp]; exact hpY2)
    · exact Or.inl ⟨fun c hc => hT2Y2 c hc, mem_erase.mpr ⟨Ne.symm hby, mem_insert_self y Y1⟩⟩
    · exact fun c hc => mem_union_left _ hc
    · exact hyS
    · intro x hxW hadj
      obtain ⟨hxb, hxJ⟩ := mem_erase.mp hxW
      exact mem_union_right _ (mem_erase.mpr ⟨hxb, closed_of_k4 hQ1J hQ1 hdeg1 hbQ1 hxJ hadj⟩)
  exact trail_false hF hΔ hT hyN hT2y hT2c hT2low hstat F.card b _ _ _ _ tr (Nat.le_add_left _ _)

/-- A low neighbour of a low hole is adjacent to every neighbour of the hole on the other side. -/
theorem low_joined {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Y1 Y2 : Finset V} (ho : Opt G 3 3 F y Y1 Y2) (hy : degIn G F y = 6)
    {b : V} (hb : b ∈ Y1) (hyb : G.Adj y b) (hb6 : degIn G F b = 6) :
    ∀ t ∈ Y2, G.Adj y t → G.Adj b t := by
  intro t ht hyt
  obtain ⟨t0, ht0, hyt0, hbt0⟩ := low_has_nbr hF hΔ hT ho hy hb hyb hb6
  by_cases htt : t0 = t
  · rw [← htt]; exact hbt0
  have d1 := ho.1.le_left hF rfl
  have d2 := ho.1.le_right hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = 3 := by omega
  have h32 : degIn G Y2 y = 3 := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4 hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, -⟩ := tight_k4 hF rfl ho.symm h32
  have hbQ1 : b ∈ Q1 := closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 (mem_insert_of_mem hb) hyb
  have hob := hopt1 b hbQ1
  have hdb : degIn G ((insert y Y1).erase b) b = 3 := by
    rw [degIn_erase_self]; exact hdeg1 b hbQ1
  have hsumb := hob.1.degIn_hole
  have h3b : degIn G Y2 b = 3 := by omega
  obtain ⟨Qb, hQbJ, hbQb, hQb, hdegb, -⟩ := tight_k4 hF rfl hob.symm h3b
  have ht0Q2 : t0 ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht0) hyt0
  have htQ2 : t ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht) hyt
  have ht0Qb : t0 ∈ Qb := closed_of_k4 hQbJ hQb hdegb hbQb (mem_insert_of_mem ht0) hbt0
  have htQb : t ∈ Qb := closed_of_k4 hQbJ hQb hdegb ht0Qb (mem_insert_of_mem ht)
    (hQ2.1 (mem_coe.mpr ht0Q2) (mem_coe.mpr htQ2) htt)
  have hbt : b ≠ t := fun e => Finset.disjoint_left.mp ho.1.2.2.1 hb (by rw [e]; exact ht)
  exact hQb.1 (mem_coe.mpr hbQb) (mem_coe.mpr htQb) hbt

/-- **The main lemma of Kostochka, Rabern and Stiebitz for the split `3 + 3`.**  Let `F` be
7-critical with all degrees at most seven and no three pairwise adjacent vertices of degree seven.
Then `F` has a vertex `y` of degree six and two 4-cliques `Q1`, `Q2` that meet in `y` alone and
together hold all neighbours of `y`, such that every vertex of degree six in `Q1 ∪ Q2` is adjacent
to every other vertex of `Q1 ∪ Q2`. -/
theorem exists_low_joined {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    ∃ (y : V) (Q1 Q2 : Finset V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ F ∧ Q2 ⊆ F ∧ Q1 ∩ Q2 = {y} ∧
      G.IsNClique 4 Q1 ∧ G.IsNClique 4 Q2 ∧ degIn G F y = 6 ∧
      (∀ x ∈ F, G.Adj y x → x ∈ Q1 ∨ x ∈ Q2) ∧
      ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t := by
  obtain ⟨y, Y1, Y2, ho, hy6, ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1⟩, ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2⟩⟩ :=
    exists_low_double_k4 hF hΔ hT
  have hdisj : ∀ x, x ∈ Y1 → x ∈ Y2 → False := fun x hx1 hx2 =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx1 hx2
  have hJ1F : insert y Y1 ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left Y2 hw
  have hY2F : Y2 ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_right (insert y Y1) hw
  have hQ2F : Q2 ⊆ F := fun w hw => by
    rcases mem_insert.mp (hQ2J hw) with e | hw2
    · rw [e]; exact ho.1.1
    · exact hY2F hw2
  have key1 : ∀ b ∈ Q1, degIn G F b = 6 → ∀ t ∈ Q2, b ≠ t → G.Adj b t := by
    intro b hb hb6 t ht hbt
    by_cases hby : b = y
    · rw [hby] at hbt ⊢
      exact hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr ht) hbt
    by_cases hty : t = y
    · rw [hty]
      exact hQ1.1 (mem_coe.mpr hb) (mem_coe.mpr hyQ1) hby
    exact low_joined hF hΔ hT ho hy6 ((mem_insert.mp (hQ1J hb)).resolve_left hby)
      (hQ1.1 (mem_coe.mpr hyQ1) (mem_coe.mpr hb) (Ne.symm hby)) hb6 t
      ((mem_insert.mp (hQ2J ht)).resolve_left hty)
      (hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr ht) (Ne.symm hty))
  have key2 : ∀ c ∈ Q2, degIn G F c = 6 → ∀ t ∈ Q1, c ≠ t → G.Adj c t := by
    intro c hc hc6 t ht hct
    by_cases hcy : c = y
    · rw [hcy] at hct ⊢
      exact hQ1.1 (mem_coe.mpr hyQ1) (mem_coe.mpr ht) hct
    by_cases hty : t = y
    · rw [hty]
      exact hQ2.1 (mem_coe.mpr hc) (mem_coe.mpr hyQ2) hcy
    exact low_joined hF hΔ hT ho.symm hy6 ((mem_insert.mp (hQ2J hc)).resolve_left hcy)
      (hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr hc) (Ne.symm hcy)) hc6 t
      ((mem_insert.mp (hQ1J ht)).resolve_left hty)
      (hQ1.1 (mem_coe.mpr hyQ1) (mem_coe.mpr ht) (Ne.symm hty))
  refine ⟨y, Q1, Q2, hyQ1, hyQ2, fun w hw => hJ1F (hQ1J hw), hQ2F, ?_, hQ1, hQ2, hy6, ?_, ?_⟩
  · ext x
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases mem_insert.mp (hQ1J hx1) with e | hxY1
      · exact e
      · rcases mem_insert.mp (hQ2J hx2) with e | hxY2
        · exact e
        · exact (hdisj x hxY1 hxY2).elim
    · intro e
      rw [e]; exact ⟨hyQ1, hyQ2⟩
  · intro x hxF hyx
    rw [← ho.1.left_union] at hxF
    rcases mem_union.mp hxF with hx1 | hx2
    · exact Or.inl (closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 hx1 hyx)
    · exact Or.inr (closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem hx2) hyx)
  · intro b hb hb6 t ht hbt
    rcases mem_union.mp hb with hb1 | hb2
    · rcases mem_union.mp ht with ht1 | ht2
      · exact hQ1.1 (mem_coe.mpr hb1) (mem_coe.mpr ht1) hbt
      · exact key1 b hb1 hb6 t ht2 hbt
    · rcases mem_union.mp ht with ht1 | ht2
      · exact key2 b hb2 hb6 t ht1 hbt
      · exact hQ2.1 (mem_coe.mpr hb2) (mem_coe.mpr ht2) hbt

/-- **Rabern's theorem at seven colours, as a hypothesis.**  L. Rabern, *Partitioning and coloring
with degree constraints* (arXiv 1202.5855, abstract, case `p = 1`): a vertex-critical graph with
`χ ≥ Δ ≥ 4` in which the vertices of degree at least `χ` span no clique on more than `(χ + 1)/2 - 2`
vertices is complete (or `O₅`).  At `χ = 7` the bound is 2: a 7-critical set with all degrees at most
seven and no three pairwise adjacent vertices of degree seven is a `K₇`.  It is not proved here. -/
def RabernSeven (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ F : Finset V, Crit G 6 F → (∀ u ∈ F, degIn G F u ≤ 7) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) →
    G.IsNClique 7 F

/-- **`K₇`, or three pairwise adjacent vertices with seven neighbours in `A + h`** (given Rabern's
theorem).  If every degree is at most nine and `G` is not 8-colourable, then `G` contains a `K₇`, or
at every optimal `(6, 2)` state of some 8-critical set there are three pairwise adjacent vertices of
`A + h` each with exactly seven neighbours in `A + h`. -/
theorem k7_or_exact_triangle (hRab : RabernSeven G) (hΔ : ∀ v, G.degree v ≤ 9)
    (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 7 Q) ∨
      ∃ U : Finset V, Crit G 8 U ∧ ∀ (h : V) (A R : Finset V), Opt G 6 2 U h A R →
        ∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A,
          G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ degIn G (insert h A) x = 7 ∧
            degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7 := by
  rcases Classical.em (∃ Q : Finset V, G.IsNClique 7 Q) with hQ | hQ
  · exact Or.inl hQ
  · right
    rw [← colOn_univ_iff] at hno
    obtain ⟨U, -, hU⟩ := exists_crit univ hno
    refine ⟨U, hU, fun h A R ho => ?_⟩
    obtain ⟨F, hFJ, -, hF, hdeg⟩ := ho.six_two_exists_crit hU hΔ
    by_contra hcon
    refine hQ ⟨F, hRab F hF (fun u hu => (hdeg u hu).2) ?_⟩
    intro x hx y hy z hz hxy hyz hxz dx dy dz
    have up : ∀ w ∈ F, degIn G F w = 7 → degIn G (insert h A) w = 7 := fun w hw dw =>
      le_antisymm (ho.six_two_degIn_J_le hU hΔ (hFJ hw)) (dw ▸ degIn_mono hFJ w)
    exact hcon ⟨x, hFJ hx, y, hFJ hy, z, hFJ hz, hxy, hyz, hxz, up x hx dx, up y hy dy, up z hz dz⟩

end BK9.Split
