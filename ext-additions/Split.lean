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
  of the two.
* `rabernSeven`: **Rabern's theorem at seven colours** (a 7-critical set with all degrees at most seven and
  no three pairwise adjacent vertices of degree seven is a `K₇`), by the proof of Kostochka, Rabern and
  Stiebitz: if two of the seven vertices are not adjacent, merge them (`merge`, `gap_pair`) and count
  (`gap_count`).
* `k7_or_exact_triangle'`: the next item with no hypothesis left.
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

/-! ### Rabern's theorem at seven colours: the last step

If two of the seven vertices are not adjacent, merge them.  The merged graph has a smaller
7-critical set through the merged vertex, which by induction is a 7-clique; so the outside
neighbours of the two vertices are three and three and form a 6-clique.  Two such 6-cliques that
share three vertices give three pairwise adjacent vertices of degree seven. -/

/-- A clique inside a `k`-colourable set has at most `k` vertices. -/
theorem card_clique_le {S Q : Finset V} {k : ℕ} (hS : ColOn G S k) (hQS : Q ⊆ S)
    (hQ : G.IsClique (Q : Set V)) : Q.card ≤ k := by
  obtain ⟨c, hc, hne⟩ := hS
  have hinj : Set.InjOn c (Q : Set V) := by
    intro u hu v hv huv
    by_contra hne'
    exact hne u (hQS (mem_coe.mp hu)) v (hQS (mem_coe.mp hv)) (hQ hu hv hne') huv
  have hle : Q.card ≤ (range k).card :=
    card_le_card_of_injOn c (by
      intro u hu
      exact mem_coe.mpr (mem_range.mpr (hc u (hQS (mem_coe.mp hu))))) hinj
  simpa using hle

/-- **Rabern's theorem at seven colours, up to its last step**: `F` is a 7-clique, or two vertices
of degree seven, one in each of the two 4-cliques, are not adjacent. -/
theorem seven_clique_or_gap {F : Finset V} (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    G.IsNClique 7 F ∨ ∃ (y : V) (Q1 Q2 : Finset V) (u w : V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ F ∧
      Q2 ⊆ F ∧ Q1 ∩ Q2 = {y} ∧ G.IsNClique 4 Q1 ∧ G.IsNClique 4 Q2 ∧ degIn G F y = 6 ∧
      (∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t) ∧
      u ∈ Q1 ∧ w ∈ Q2 ∧ u ≠ w ∧ ¬ G.Adj u w ∧ degIn G F u = 7 ∧ degIn G F w = 7 := by
  obtain ⟨y, Q1, Q2, hyQ1, hyQ2, hQ1F, hQ2F, hint, hQ1, hQ2, hy6, -, hjoin⟩ :=
    exists_low_joined hF hΔ hT
  by_cases hall : ∀ u ∈ Q1, ∀ w ∈ Q2, u ≠ w → G.Adj u w
  · left
    have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
    have hZc : G.IsClique ((Q1 ∪ Q2 : Finset V) : Set V) := by
      intro p hp q hq hpq
      rcases mem_union.mp (mem_coe.mp hp) with hp1 | hp2
      · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
        · exact hQ1.1 (mem_coe.mpr hp1) (mem_coe.mpr hq1) hpq
        · exact hall p hp1 q hq2 hpq
      · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
        · exact (hall q hq1 p hp2 (Ne.symm hpq)).symm
        · exact hQ2.1 (mem_coe.mpr hp2) (mem_coe.mpr hq2) hpq
    have hcard : (Q1 ∪ Q2).card = 7 := by
      have e1 := card_union_add_card_inter Q1 Q2
      rw [hint, card_singleton, hQ1.2, hQ2.2] at e1
      omega
    have hFZ : F ⊆ Q1 ∪ Q2 := by
      intro v hv
      by_contra hvZ
      have hsub : Q1 ∪ Q2 ⊆ F.erase v := fun z hz =>
        mem_erase.mpr ⟨fun e => hvZ (by rw [← e]; exact hz), hZF hz⟩
      have hle := card_clique_le (hF.2 v hv) hsub hZc
      omega
    have hFeq : F = Q1 ∪ Q2 := subset_antisymm hFZ hZF
    rw [hFeq]
    exact ⟨hZc, hcard⟩
  · right
    push Not at hall
    obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hall
    have hdeg7 : ∀ v ∈ F, degIn G F v ≠ 6 → degIn G F v = 7 := fun v hv hne => by
      have a1 := hΔ v hv
      have a2 := hF.le_degIn hv
      omega
    have hu7 : degIn G F u = 7 := hdeg7 u (hQ1F hu) (fun h6 =>
      hnadj (hjoin u (mem_union_left _ hu) h6 w (mem_union_right _ hw) huw))
    have hw7 : degIn G F w = 7 := hdeg7 w (hQ2F hw) (fun h6 =>
      hnadj (hjoin w (mem_union_right _ hw) h6 u (mem_union_left _ hu) (Ne.symm huw)).symm)
    exact ⟨y, Q1, Q2, u, w, hyQ1, hyQ2, hQ1F, hQ2F, hint, hQ1, hQ2, hy6, hjoin, hu, hw, huw,
      hnadj, hu7, hw7⟩

/-- `G` with the neighbours of `w` given to `u` as well.  (The vertex `w` keeps its edges; it is
left out of the sets we look at, so this is `G` with `w` merged into `u`.) -/
def merge (G : SimpleGraph V) (u w : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun p q => G.Adj p q ∨ (p = u ∧ G.Adj w q)

theorem merge_adj {u w p q : V} : (merge G u w).Adj p q ↔
    p ≠ q ∧ (G.Adj p q ∨ (p = u ∧ G.Adj w q) ∨ (q = u ∧ G.Adj w p)) := by
  unfold merge
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hpq, (h' | h') | (h' | h')⟩
    · exact ⟨hpq, Or.inl h'⟩
    · exact ⟨hpq, Or.inr (Or.inl h')⟩
    · exact ⟨hpq, Or.inl h'.symm⟩
    · exact ⟨hpq, Or.inr (Or.inr h')⟩
  · rintro ⟨hpq, h' | h' | h'⟩
    · exact ⟨hpq, Or.inl (Or.inl h')⟩
    · exact ⟨hpq, Or.inl (Or.inr h')⟩
    · exact ⟨hpq, Or.inr (Or.inr h')⟩

noncomputable instance mergeDecidable (u w : V) : DecidableRel (merge G u w).Adj :=
  Classical.decRel _

theorem merge_adj_of_ne {u w p q : V} (hp : p ≠ u) (hq : q ≠ u) :
    (merge G u w).Adj p q ↔ G.Adj p q := by
  rw [merge_adj]
  constructor
  · rintro ⟨-, h' | ⟨e, -⟩ | ⟨e, -⟩⟩
    · exact h'
    · exact absurd e hp
    · exact absurd e hq
  · exact fun h' => ⟨G.ne_of_adj h', Or.inl h'⟩

/-- A colouring of the merged graph gives a colouring of `G`. -/
theorem colOn_of_merge {F : Finset V} {u w : V} (hu : u ∈ F) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hc : ColOn (merge G u w) (F.erase w) 6) : ColOn G F 6 := by
  obtain ⟨c, hlt, hne⟩ := hc
  have huF : u ∈ F.erase w := mem_erase.mpr ⟨huw, hu⟩
  refine ⟨fun v => if v = w then c u else c v, ?_, ?_⟩
  · intro v hv
    show (if v = w then c u else c v) < 6
    by_cases hvw : v = w
    · rw [if_pos hvw]; exact hlt u huF
    · rw [if_neg hvw]; exact hlt v (mem_erase.mpr ⟨hvw, hv⟩)
  · intro p hp q hq hpq
    show (if p = w then c u else c p) ≠ (if q = w then c u else c q)
    by_cases hpw : p = w
    · rw [hpw] at hpq
      have hqw : q ≠ w := (G.ne_of_adj hpq).symm
      have huq : u ≠ q := fun e => hnadj (by rw [e]; exact hpq.symm)
      rw [if_pos hpw, if_neg hqw]
      exact hne u huF q (mem_erase.mpr ⟨hqw, hq⟩)
        (merge_adj.mpr ⟨huq, Or.inr (Or.inl ⟨rfl, hpq⟩)⟩)
    · by_cases hqw : q = w
      · rw [hqw] at hpq
        have hup : u ≠ p := fun e => hnadj (by rw [e]; exact hpq)
        rw [if_neg hpw, if_pos hqw]
        exact (hne u huF p (mem_erase.mpr ⟨hpw, hp⟩)
          (merge_adj.mpr ⟨hup, Or.inr (Or.inl ⟨rfl, hpq.symm⟩)⟩)).symm
      · rw [if_neg hpw, if_neg hqw]
        exact hne p (mem_erase.mpr ⟨hpw, hp⟩) q (mem_erase.mpr ⟨hqw, hq⟩)
          (merge_adj.mpr ⟨G.ne_of_adj hpq, Or.inl hpq⟩)

/-- Away from `u`, a vertex has at most as many neighbours in the merged graph as in `G`, with
`w` put back. -/
theorem degIn_merge_le {u w v : V} {S : Finset V} (hvu : v ≠ u) (hwS : w ∉ S) :
    degIn (merge G u w) S v ≤ degIn G (insert w S) v := by
  unfold degIn
  refine card_le_card_of_injOn (fun x => if G.Adj v x then x else w) ?_ ?_
  · intro x hx
    obtain ⟨hxS, hadj⟩ := mem_anchors.mp (mem_coe.mp hx)
    rw [merge_adj] at hadj
    have key : (if G.Adj v x then x else w) ∈ anchors G (insert w S) v := by
      by_cases h' : G.Adj v x
      · rw [if_pos h']; exact mem_anchors.mpr ⟨mem_insert_of_mem hxS, h'⟩
      · rw [if_neg h']
        rcases hadj with ⟨-, h'' | ⟨e, -⟩ | ⟨-, h''⟩⟩
        · exact absurd h'' h'
        · exact absurd e hvu
        · exact mem_anchors.mpr ⟨mem_insert_self w S, h''.symm⟩
    exact mem_coe.mpr key
  · intro x1 hx1 x2 hx2 heq
    obtain ⟨hx1S, hadj1⟩ := mem_anchors.mp (mem_coe.mp hx1)
    obtain ⟨hx2S, hadj2⟩ := mem_anchors.mp (mem_coe.mp hx2)
    rw [merge_adj] at hadj1 hadj2
    have heq' : (if G.Adj v x1 then x1 else w) = (if G.Adj v x2 then x2 else w) := heq
    by_cases h1 : G.Adj v x1
    · by_cases h2 : G.Adj v x2
      · rw [if_pos h1, if_pos h2] at heq'
        exact heq'
      · rw [if_pos h1, if_neg h2] at heq'
        exact absurd (by rw [← heq']; exact hx1S) hwS
    · by_cases h2 : G.Adj v x2
      · rw [if_neg h1, if_pos h2] at heq'
        exact absurd (by rw [heq']; exact hx2S) hwS
      · have e1 : x1 = u := by
          rcases hadj1 with ⟨-, h'' | ⟨e, -⟩ | ⟨e, -⟩⟩
          · exact absurd h'' h1
          · exact absurd e hvu
          · exact e
        have e2 : x2 = u := by
          rcases hadj2 with ⟨-, h'' | ⟨e, -⟩ | ⟨e, -⟩⟩
          · exact absurd h'' h2
          · exact absurd e hvu
          · exact e
        rw [e1, e2]

/-- A neighbour of `u` has at most as many neighbours in the merged graph as in `G`. -/
theorem degIn_merge_le_of_adj {u w v : V} {S : Finset V} (hvu : G.Adj v u) :
    degIn (merge G u w) S v ≤ degIn G S v := by
  unfold degIn
  refine card_le_card fun x hx => ?_
  obtain ⟨hxS, hadj⟩ := mem_anchors.mp hx
  rw [merge_adj] at hadj
  refine mem_anchors.mpr ⟨hxS, ?_⟩
  rcases hadj with ⟨-, h' | ⟨e, -⟩ | ⟨e, -⟩⟩
  · exact h'
  · exact absurd e (G.ne_of_adj hvu)
  · rw [e]; exact hvu

theorem card_le_degIn {S T : Finset V} {v : V} (hTS : T ⊆ S) (hadj : ∀ x ∈ T, G.Adj v x) :
    T.card ≤ degIn G S v :=
  card_le_card fun x hx => mem_anchors.mpr ⟨hTS hx, hadj x hx⟩

theorem degIn_erase_add {S : Finset V} {v x : V} (hx : x ∈ S) (hadj : G.Adj v x) :
    degIn G (S.erase x) v + 1 = degIn G S v := by
  have h' := degIn_insert_of_notMem (G := G) (S := S.erase x) (v := x) (x := v) (notMem_erase x S)
  rw [insert_erase hx, if_pos hadj] at h'
  omega

theorem degIn_sdiff_add {F Z : Finset V} (hZF : Z ⊆ F) (v : V) :
    degIn G F v = degIn G (F \ Z) v + degIn G Z v := by
  have hd : Disjoint (F \ Z) Z := Finset.disjoint_left.mpr fun x hx hz => (mem_sdiff.mp hx).2 hz
  have h' := degIn_union (G := G) hd v
  rw [Finset.sdiff_union_of_subset hZF] at h'
  exact h'

/-- Seven distinct neighbours. -/
theorem seven_le_degIn {S A B : Finset V} {v s t : V} (hA : A ⊆ S) (hB : B ⊆ S) (hs : s ∈ S)
    (ht : t ∈ S) (hAB : Disjoint A B) (hAc : A.card = 2) (hBc : B.card = 3) (htA : t ∉ A)
    (htB : t ∉ B) (hsA : s ∉ A) (hsB : s ∉ B) (hst : s ≠ t) (hadjA : ∀ x ∈ A, G.Adj v x)
    (hadjB : ∀ x ∈ B, G.Adj v x) (hvs : G.Adj v s) (hvt : G.Adj v t) : 7 ≤ degIn G S v := by
  have hsub : insert s (insert t (A ∪ B)) ⊆ anchors G S v := by
    intro x hx
    rcases mem_insert.mp hx with e | hx
    · rw [e]; exact mem_anchors.mpr ⟨hs, hvs⟩
    · rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_anchors.mpr ⟨ht, hvt⟩
      · rcases mem_union.mp hx with hx | hx
        · exact mem_anchors.mpr ⟨hA hx, hadjA x hx⟩
        · exact mem_anchors.mpr ⟨hB hx, hadjB x hx⟩
  have h1 : t ∉ A ∪ B := fun h' => (mem_union.mp h').elim htA htB
  have h2 : s ∉ insert t (A ∪ B) := fun h' => (mem_insert.mp h').elim hst
    (fun h'' => (mem_union.mp h'').elim hsA hsB)
  have hc := card_le_card hsub
  have c1 : (insert s (insert t (A ∪ B))).card = (insert t (A ∪ B)).card + 1 :=
    card_insert_of_notMem h2
  have c2 : (insert t (A ∪ B)).card = (A ∪ B).card + 1 := card_insert_of_notMem h1
  have c3 : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hAB
  have c4 : degIn G S v = (anchors G S v).card := rfl
  omega

/-- **Two non-adjacent vertices, one in each 4-clique.**  Their neighbours outside the seven
vertices are three and three, disjoint, and together a clique. -/
theorem gap_pair {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      Crit G' 6 F' → (∀ v ∈ F', degIn G' F' v ≤ 7) →
      (∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', G'.Adj x y → G'.Adj y z → G'.Adj x z →
        degIn G' F' x = 7 → degIn G' F' y = 7 → degIn G' F' z = 7 → False) → G'.IsNClique 7 F')
    (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique 4 Q1) (hQ2 : G.IsNClique 4 Q2)
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (anchors G (F \ (Q1 ∪ Q2)) u).card = 3 ∧ (anchors G (F \ (Q1 ∪ Q2)) w).card = 3 ∧
      Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) ∧
      ∀ p ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w,
        ∀ q ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, p ≠ q → G.Adj p q := by
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huF := hQ1F hu
  have hwF := hQ2F hw
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have hu6 : degIn G F u ≠ 6 := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ 6 := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4 hF hΔ hT hQ1F hQ1 hy1
  obtain ⟨c, hcQ2, hcy, hc6⟩ := exists_low_of_k4 hF hΔ hT hQ2F hQ2 hy2
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hcZ : c ∈ Q1 ∪ Q2 := mem_union_right _ hcQ2
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hac : a ≠ c := fun e => hay (hnot12 a haQ1 (by rw [e]; exact hcQ2))
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have hcu : c ≠ u := fun e => hu6 (by rw [← e]; exact hc6)
  have hcw : c ≠ w := fun e => hw6 (by rw [← e]; exact hc6)
  have hcQ1 : c ∉ Q1 := fun h' => hcy (hnot12 c h' hcQ2)
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  -- the merged graph and a critical set in it
  have hnc : ¬ ColOn (merge G u w) (F.erase w) 6 := fun hc =>
    hF.1 (colOn_of_merge huF huw hnadj hc)
  obtain ⟨Fs, hFsub, hFs⟩ := exists_crit (G := merge G u w) (F.erase w) hnc
  have hFsF : Fs ⊆ F := fun x hx => (mem_erase.mp (hFsub hx)).2
  have hwFs : w ∉ Fs := fun h' => (mem_erase.mp (hFsub h')).1 rfl
  have hlowout : ∀ l ∈ F, degIn G F l = 6 → G.Adj l u → G.Adj l w → l ∉ Fs := by
    intro l _ hl6 hlu hlw hl
    have e1 := hFs.le_degIn hl
    have e2 := degIn_merge_le_of_adj (G := G) (w := w) (S := Fs) hlu
    have e3 := degIn_mono (G := G) hFsub l
    have e4 := degIn_erase_add (G := G) hwF hlw
    omega
  have haFs : a ∉ Fs :=
    hlowout a (hQ1F haQ1) ha6 (hjoin a haZ ha6 u huZ hau) (hjoin a haZ ha6 w hwZ haw)
  have hcFs : c ∉ Fs :=
    hlowout c (hQ2F hcQ2) hc6 (hjoin c hcZ hc6 u huZ hcu) (hjoin c hcZ hc6 w hwZ hcw)
  have hZout : ∀ v ∈ Q1 ∪ Q2, v ≠ u → v ∉ Fs := by
    intro v hvZ hvu hv
    have hvw : v ≠ w := fun e => hwFs (by rw [← e]; exact hv)
    by_cases h6 : degIn G F v = 6
    · exact hlowout v (hZF hvZ) h6 (hjoin v hvZ h6 u huZ hvu) (hjoin v hvZ h6 w hwZ hvw) hv
    · have hva : a ≠ v := fun e => h6 (by rw [← e]; exact ha6)
      have hvc : c ≠ v := fun e => h6 (by rw [← e]; exact hc6)
      have adja : G.Adj v a := (hjoin a haZ ha6 v hvZ hva).symm
      have adjc : G.Adj v c := (hjoin c hcZ hc6 v hvZ hvc).symm
      have e1 := hFs.le_degIn hv
      have e2 := degIn_merge_le (G := G) (u := u) (w := w) (v := v) (S := Fs) hvu hwFs
      have hsub : insert w Fs ⊆ (F.erase a).erase c := by
        intro x hx
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact mem_erase.mpr ⟨Ne.symm hcw, mem_erase.mpr ⟨Ne.symm haw, hwF⟩⟩
        · exact mem_erase.mpr ⟨fun e => hcFs (by rw [← e]; exact hx),
            mem_erase.mpr ⟨fun e => haFs (by rw [← e]; exact hx), hFsF hx⟩⟩
      have e3 := degIn_mono (G := G) hsub v
      have e4 := degIn_erase_add (G := G) (S := F.erase a) (v := v) (x := c)
        (mem_erase.mpr ⟨Ne.symm hac, hQ2F hcQ2⟩) adjc
      have e5 := degIn_erase_add (G := G) (S := F) (v := v) (x := a) (hQ1F haQ1) adja
      have e6 := hΔ v (hZF hvZ)
      omega
  have huFs : u ∈ Fs := by
    by_contra huFs
    obtain ⟨col, hlt, hne⟩ := (hF.2 w hwF).mono hFsub
    refine hFs.1 ⟨col, hlt, fun p hp q hq hpq => hne p hp q hq ?_⟩
    exact (merge_adj_of_ne (fun e => huFs (by rw [← e]; exact hp))
      (fun e => huFs (by rw [← e]; exact hq))).mp hpq
  have hFsZ : ∀ x ∈ Fs, x ≠ u → x ∈ F \ (Q1 ∪ Q2) := fun x hx hxu =>
    mem_sdiff.mpr ⟨hFsF hx, fun hxZ => hZout x hxZ hxu hx⟩
  have hanch : anchors (merge G u w) Fs u ⊆
      anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w := by
    intro x hx
    obtain ⟨hxFs, hadj⟩ := mem_anchors.mp hx
    rw [merge_adj] at hadj
    obtain ⟨hne, hadj⟩ := hadj
    have hxO := hFsZ x hxFs (Ne.symm hne)
    rcases hadj with h' | ⟨-, h'⟩ | ⟨e, -⟩
    · exact mem_union_left _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact mem_union_right _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact absurd e.symm hne
  have hZu : 4 ≤ degIn G (Q1 ∪ Q2) u := by
    have hle : (insert c (Q1.erase u)).card ≤ degIn G (Q1 ∪ Q2) u :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hcZ
        · exact mem_union_left _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin c hcZ hc6 u huZ hcu).symm
        · exact hQ1.1 (mem_coe.mpr hu) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert c (Q1.erase u)).card = (Q1.erase u).card + 1 :=
      card_insert_of_notMem (fun h' => hcQ1 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hu
    have c3 := hQ1.2
    omega
  have hZw : 4 ≤ degIn G (Q1 ∪ Q2) w := by
    have hle : (insert a (Q2.erase w)).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact haZ
        · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
        · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hw
    have c3 := hQ2.2
    omega
  have e1 := hFs.le_degIn huFs
  have e2 : degIn (merge G u w) Fs u ≤
      (anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w).card := card_le_card hanch
  have e3 := card_union_le (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w)
  have e4 := degIn_sdiff_add (G := G) hZF u
  have e5 := degIn_sdiff_add (G := G) hZF w
  have e6 := hΔ u huF
  have e7 := hΔ w hwF
  have r1 : degIn G (F \ (Q1 ∪ Q2)) u = (anchors G (F \ (Q1 ∪ Q2)) u).card := rfl
  have r2 : degIn G (F \ (Q1 ∪ Q2)) w = (anchors G (F \ (Q1 ∪ Q2)) w).card := rfl
  have r3 : degIn (merge G u w) Fs u = (anchors (merge G u w) Fs u).card := rfl
  have hA : (anchors G (F \ (Q1 ∪ Q2)) u).card = 3 := by omega
  have hB : (anchors G (F \ (Q1 ∪ Q2)) w).card = 3 := by omega
  have hUc : (anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w).card = 6 := by omega
  have hdisjO : Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
    have e8 := card_union_add_card_inter (anchors G (F \ (Q1 ∪ Q2)) u)
      (anchors G (F \ (Q1 ∪ Q2)) w)
    omega
  have heqA : anchors (merge G u w) Fs u =
      anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w :=
    eq_of_subset_of_card_le hanch (by omega)
  have hOFs : anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w ⊆ Fs := fun x hx => by
    rw [← heqA] at hx
    exact (mem_anchors.mp hx).1
  have hdegu : degIn (merge G u w) Fs u ≤ 6 := by omega
  have hdeg' : ∀ v ∈ Fs, v ≠ u → degIn (merge G u w) Fs v ≤ degIn G F v := fun v _ hvu =>
    le_trans (degIn_merge_le (G := G) hvu hwFs)
      (degIn_mono (G := G) (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hwF
        · exact hFsF hx) v)
  have hcardlt : Fs.card < F.card := by
    have c1 := card_le_card hFsub
    have c2 := card_erase_of_mem hwF
    have c3 : 0 < F.card := card_pos.mpr ⟨w, hwF⟩
    omega
  have hK := ih (merge G u w) Fs hcardlt hFs
    (fun v hv => by
      by_cases hvu : v = u
      · rw [hvu]; omega
      · exact le_trans (hdeg' v hv hvu) (hΔ v (hFsF hv)))
    (fun x hx y' hy' z hz hxy hyz hxz dx dy dz => by
      have hxu : x ≠ u := fun e => by rw [e] at dx; omega
      have hyu : y' ≠ u := fun e => by rw [e] at dy; omega
      have hzu : z ≠ u := fun e => by rw [e] at dz; omega
      have up : ∀ v ∈ Fs, v ≠ u → degIn (merge G u w) Fs v = 7 → degIn G F v = 7 :=
        fun v hv hvu dv => by
          have a1 := hdeg' v hv hvu
          have a2 := hΔ v (hFsF hv)
          omega
      exact hT x (hFsF hx) y' (hFsF hy') z (hFsF hz) ((merge_adj_of_ne hxu hyu).mp hxy)
        ((merge_adj_of_ne hyu hzu).mp hyz) ((merge_adj_of_ne hxu hzu).mp hxz)
        (up x hx hxu dx) (up y' hy' hyu dy) (up z hz hzu dz))
  have hOne : ∀ p ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, p ≠ u := by
    intro p hp e
    have hpO : p ∈ F \ (Q1 ∪ Q2) := by
      rcases mem_union.mp hp with h' | h'
      · exact (mem_anchors.mp h').1
      · exact (mem_anchors.mp h').1
    exact (mem_sdiff.mp hpO).2 (by rw [e]; exact huZ)
  exact ⟨hA, hB, hdisjO, fun p hp q hq hpq => (merge_adj_of_ne (hOne p hp) (hOne q hq)).mp
    (hK.1 (mem_coe.mpr (hOFs hp)) (mem_coe.mpr (hOFs hq)) hpq)⟩

/-- The count that ends the proof: two 6-cliques of outside neighbours give three pairwise adjacent
vertices of degree seven. -/
theorem gap_count {F Z : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {u u' w : V} (huZ : u ∈ Z) (hu'Z : u' ∈ Z) (hwZ : w ∈ Z) (huF : u ∈ F) (hu'F : u' ∈ F)
    (hwF : w ∈ F) (huu' : u ≠ u') {Ou Ou' Ow : Finset V}
    (hOu : ∀ p ∈ Ou, p ∈ F ∧ p ∉ Z ∧ G.Adj u p) (hOu' : ∀ p ∈ Ou', p ∈ F ∧ p ∉ Z ∧ G.Adj u' p)
    (hOw : ∀ p ∈ Ow, p ∈ F ∧ p ∉ Z ∧ G.Adj w p)
    (cu : Ou.card = 3) (cu' : Ou'.card = 3) (cw : Ow.card = 3)
    (d1 : Disjoint Ou Ow) (d2 : Disjoint Ou' Ow)
    (k1 : ∀ p ∈ Ou ∪ Ow, ∀ q ∈ Ou ∪ Ow, p ≠ q → G.Adj p q)
    (k2 : ∀ p ∈ Ou' ∪ Ow, ∀ q ∈ Ou' ∪ Ow, p ≠ q → G.Adj p q) : False := by
  by_cases hsub : Ou' ⊆ Ou
  · have hEq : Ou' = Ou := eq_of_subset_of_card_le hsub (by omega)
    have h7 : ∀ p ∈ Ou, degIn G F p = 7 := by
      intro p hp
      have hp' : p ∈ Ou' := by rw [hEq]; exact hp
      have hge := seven_le_degIn (G := G) (S := F) (A := Ou.erase p) (B := Ow) (v := p) (s := u)
        (t := u') (fun x hx => (hOu x (mem_erase.mp hx).2).1) (fun x hx => (hOw x hx).1) huF hu'F
        (Finset.disjoint_left.mpr fun x hx hx' =>
          Finset.disjoint_left.mp d1 (mem_erase.mp hx).2 hx')
        (by have c1 := card_erase_of_mem hp; omega) cw
        (fun h' => (hOu u' (mem_erase.mp h').2).2.1 hu'Z) (fun h' => (hOw u' h').2.1 hu'Z)
        (fun h' => (hOu u (mem_erase.mp h').2).2.1 huZ) (fun h' => (hOw u h').2.1 huZ) huu'
        (fun x hx => k1 p (mem_union_left _ hp) x (mem_union_left _ (mem_erase.mp hx).2)
          (Ne.symm (mem_erase.mp hx).1))
        (fun x hx => k1 p (mem_union_left _ hp) x (mem_union_right _ hx)
          (fun e => Finset.disjoint_left.mp d1 hp (by rw [e]; exact hx)))
        (hOu p hp).2.2.symm (hOu' p hp').2.2.symm
      have hle := hΔ p (hOu p hp).1
      omega
    obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < Ou.card)
    exact hT p (hOu p hp).1 q (hOu q hq).1 s (hOu s hs).1
      (k1 p (mem_union_left _ hp) q (mem_union_left _ hq) hpq)
      (k1 q (mem_union_left _ hq) s (mem_union_left _ hs) hqs)
      (k1 p (mem_union_left _ hp) s (mem_union_left _ hs) hps) (h7 p hp) (h7 q hq) (h7 s hs)
  · obtain ⟨x, hxOu', hxOu⟩ := not_subset.mp hsub
    have hxOw : x ∉ Ow := fun h' => Finset.disjoint_left.mp d2 hxOu' h'
    have h7 : ∀ q ∈ Ow, degIn G F q = 7 := by
      intro q hq
      have hge := seven_le_degIn (G := G) (S := F) (A := Ow.erase q) (B := Ou) (v := q) (s := w)
        (t := x) (fun z hz => (hOw z (mem_erase.mp hz).2).1) (fun z hz => (hOu z hz).1) hwF
        (hOu' x hxOu').1
        (Finset.disjoint_left.mpr fun z hz hz' =>
          Finset.disjoint_left.mp d1 hz' (mem_erase.mp hz).2)
        (by have c1 := card_erase_of_mem hq; omega) cu
        (fun h' => hxOw (mem_erase.mp h').2) hxOu
        (fun h' => (hOw w (mem_erase.mp h').2).2.1 hwZ) (fun h' => (hOu w h').2.1 hwZ)
        (fun e => (hOu' x hxOu').2.1 (by rw [← e]; exact hwZ))
        (fun z hz => k1 q (mem_union_right _ hq) z (mem_union_right _ (mem_erase.mp hz).2)
          (Ne.symm (mem_erase.mp hz).1))
        (fun z hz => k1 q (mem_union_right _ hq) z (mem_union_left _ hz)
          (fun e => Finset.disjoint_left.mp d1 hz (by rw [← e]; exact hq)))
        (hOw q hq).2.2.symm
        (k2 q (mem_union_right _ hq) x (mem_union_left _ hxOu')
          (fun e => hxOw (by rw [← e]; exact hq)))
      have hle := hΔ q (hOw q hq).1
      omega
    obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < Ow.card)
    exact hT p (hOw p hp).1 q (hOw q hq).1 s (hOw s hs).1
      (k1 p (mem_union_right _ hp) q (mem_union_right _ hq) hpq)
      (k1 q (mem_union_right _ hq) s (mem_union_right _ hs) hqs)
      (k1 p (mem_union_right _ hp) s (mem_union_right _ hs) hps) (h7 p hp) (h7 q hq) (h7 s hs)

/-- Two non-adjacent vertices, one in each 4-clique, are impossible. -/
theorem gap_false {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      Crit G' 6 F' → (∀ v ∈ F', degIn G' F' v ≤ 7) →
      (∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', G'.Adj x y → G'.Adj y z → G'.Adj x z →
        degIn G' F' x = 7 → degIn G' F' y = 7 → degIn G' F' z = 7 → False) → G'.IsNClique 7 F')
    (hF : Crit G 6 F) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique 4 Q1) (hQ2 : G.IsNClique 4 Q2)
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) : False := by
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have hwF := hQ2F hw
  obtain ⟨hA, hB, hdAB, hclAB⟩ :=
    gap_pair ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hjoin hu hw huw hnadj
  have hu6 : degIn G F u ≠ 6 := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ 6 := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  have hw7 : degIn G F w = 7 := by
    have a1 := hΔ w hwF
    have a2 := hF.le_degIn hwF
    omega
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4 hF hΔ hT hQ1F hQ1 hy1
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have huy : u ≠ y := fun e =>
    hnadj (hQ2.1 (mem_coe.mpr (by rw [e]; exact hy2)) (mem_coe.mpr hw) huw)
  obtain ⟨u', hu'Q1, hu'y, hu'a, hu'u⟩ : ∃ v ∈ Q1, v ≠ y ∧ v ≠ a ∧ v ≠ u := by
    have hpos : 0 < (((Q1.erase y).erase a).erase u).card := by
      have c1 := card_erase_of_mem hy1
      have c2 := card_erase_of_mem (mem_erase.mpr ⟨hay, haQ1⟩)
      have c3 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hau, mem_erase.mpr ⟨huy, hu⟩⟩)
      have c4 := hQ1.2
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hv1 := mem_erase.mp hv
    have hv2 := mem_erase.mp hv1.2
    have hv3 := mem_erase.mp hv2.2
    exact ⟨v, hv3.2, hv3.1, hv2.1, hv1.1⟩
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  have hu'Q2 : u' ∉ Q2 := fun h' => hu'y (hnot12 u' hu'Q1 h')
  have hu'Z : u' ∈ Q1 ∪ Q2 := mem_union_left _ hu'Q1
  have hnadj' : ¬ G.Adj u' w := by
    intro hadj
    have hle : (insert u' (insert a (Q2.erase w))).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hu'Z
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact haZ
          · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hadj.symm
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
          · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
              (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert u' (insert a (Q2.erase w))).card = (insert a (Q2.erase w)).card + 1 :=
      card_insert_of_notMem (fun h' => (mem_insert.mp h').elim hu'a
        (fun h'' => hu'Q2 (mem_erase.mp h'').2))
    have c2 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c3 := card_erase_of_mem hw
    have c4 := hQ2.2
    have c5 := degIn_sdiff_add (G := G) hZF w
    have r2 : degIn G (F \ (Q1 ∪ Q2)) w = (anchors G (F \ (Q1 ∪ Q2)) w).card := rfl
    omega
  have hu'w : u' ≠ w := fun e => hu'Q2 (by rw [e]; exact hw)
  obtain ⟨hA', -, hdA'B, hclA'B⟩ :=
    gap_pair ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hjoin hu'Q1 hw hu'w hnadj'
  have hmem : ∀ (v p : V), p ∈ anchors G (F \ (Q1 ∪ Q2)) v →
      p ∈ F ∧ p ∉ Q1 ∪ Q2 ∧ G.Adj v p := fun v p hp =>
    ⟨(mem_sdiff.mp (mem_anchors.mp hp).1).1, (mem_sdiff.mp (mem_anchors.mp hp).1).2,
      (mem_anchors.mp hp).2⟩
  exact gap_count hΔ hT huZ hu'Z hwZ (hQ1F hu) (hQ1F hu'Q1) hwF (Ne.symm hu'u)
    (fun p hp => hmem u p hp) (fun p hp => hmem u' p hp) (fun p hp => hmem w p hp)
    hA hA' hB hdAB hdA'B hclAB hclA'B

/-- Rabern's theorem at seven colours, by induction on the number of vertices. -/
theorem rabern_seven_aux : ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V),
    F.card ≤ n → Crit G 6 F → (∀ u ∈ F, degIn G F u ≤ 7) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) → G.IsNClique 7 F := by
  intro n
  induction n with
  | zero =>
    intro G inst F hn hF _ _
    exact (hF.1 (colOn_of_card_le (by omega))).elim
  | succ n ih =>
    intro G inst F hn hF hΔ hT
    rcases seven_clique_or_gap hF hΔ hT with hK | ⟨y, Q1, Q2, u, w, hy1, hy2, hQ1F, hQ2F, hint,
      hQ1, hQ2, -, hjoin, hu, hw, huw, hnadj, -, -⟩
    · exact hK
    · exact (gap_false (by
        intro G' inst' F' hlt
        exact ih G' F' (by omega)) hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hjoin hu hw huw
        hnadj).elim

/-- **Rabern's theorem at seven colours** (Rabern, *Partitioning and coloring with degree
constraints*, case `χ = 7`; the proof follows Kostochka, Rabern and Stiebitz).  A 7-critical set
with all degrees at most seven and no three pairwise adjacent vertices of degree seven is a `K₇`. -/
theorem rabernSeven (G : SimpleGraph V) [DecidableRel G.Adj] : RabernSeven G :=
  fun F hF hΔ hT => rabern_seven_aux F.card G F le_rfl hF hΔ hT

/-- **`K₇` or three exact vertices in a triangle**, with no hypothesis left.  If every degree is at
most nine and `G` is not 8-colourable, then `G` contains a `K₇`, or some 8-critical set has at every
optimal `(6, 2)` state three pairwise adjacent vertices of `A + h` with exactly seven neighbours in
`A + h` each. -/
theorem k7_or_exact_triangle' (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 7 Q) ∨
      ∃ U : Finset V, Crit G 8 U ∧ ∀ (h : V) (A R : Finset V), Opt G 6 2 U h A R →
        ∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A,
          G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧ degIn G (insert h A) x = 7 ∧
            degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7 :=
  k7_or_exact_triangle (rabernSeven G) hΔ hno

/-! ### Around the cycle of holes and around a vertex with seven neighbours in `A` -/

/-- **Room around the cycle of holes.**  In a graph with no `K₇`, at an optimal `(6, 2)` state: for
every vertex `v` of the cycle of holes and every `w` in `A`, the neighbours of `w` in `A`, plus one
if `w` is adjacent to `v`, are at most seven.  So a vertex of `A` with seven neighbours in `A` is
adjacent to no vertex of the cycle, and the seven neighbours in `A` of a cycle vertex have at most
six neighbours in `A` each. -/
theorem Opt.six_two_cycle_room (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) :
    ∃ C ⊆ insert h R, h ∈ C ∧ OddCycleOn G C ∧ (∀ v ∈ C, degIn G (insert h R) v = 2) ∧
      ∀ v ∈ C, Opt G 6 2 U v A ((insert h R).erase v) ∧ degIn G A v = 7 ∧
        ∀ w ∈ A, degIn G A w + (if G.Adj w v then 1 else 0) ≤ 7 := by
  obtain ⟨C, hCJ, hhC, hodd, hdeg, hall⟩ := ho.six_two_cycle hU hΔ hK
  refine ⟨C, hCJ, hhC, hodd, hdeg, fun v hv => ⟨(hall v hv).1, (hall v hv).2, fun w hw => ?_⟩⟩
  have hov := (hall v hv).1
  have h7 := hov.six_two_degIn_J_le hU hΔ (mem_insert_of_mem hw)
  rw [degIn_insert_of_notMem hov.1.notMem_left] at h7
  exact h7

/-- **The neighbours in `R` of a vertex with seven neighbours in `A`.**  At an optimal `(6, 2)` state
(no assumption on cliques), a vertex `y` of `A` with seven neighbours in `A` has exactly two
neighbours in `R`, and each of them has at least seven neighbours in `A`. -/
theorem Opt.six_two_heavy (hΔ : ∀ v, G.degree v ≤ 9) (ho : Opt G 6 2 U h A R) {y u : V}
    (hy : y ∈ A) (hu : u ∈ R) (hadj : G.Adj u y) (h7 : degIn G A y = 7) :
    degIn G R y = 2 ∧ 7 ≤ degIn G A u := by
  have hyR : y ∉ R := fun hyR => Finset.disjoint_left.mp ho.1.2.2.1 hy hyR
  have hsum : degIn G A y + degIn G R y ≤ G.degree y := by
    rw [← degIn_union ho.1.2.2.1]
    exact degIn_le_degree _ _
  have h9 := hΔ y
  have h2 : degIn G R y = 2 := by
    by_contra hne
    have hlt : degIn G R y < 2 := by omega
    have hc : ColOn G (insert y R) 2 := by
      refine colOn_of_degIn_lt (v := y) ?_ ?_
      · rw [erase_insert hyR]
        exact ho.1.2.2.2.2
      · rw [degIn_insert_self]
        exact hlt
    have hle := ho.cross_le hy hc
    omega
  refine ⟨h2, ?_⟩
  by_cases hc : ColOn G (insert u (A.erase y)) 6
  · have hex := ho.six_two_exchange hy hu hadj h7 h2 hc
    omega
  · obtain ⟨F, hFsub, hF⟩ := exists_crit (insert u (A.erase y)) hc
    have huF : u ∈ F := by
      by_contra huF
      refine hF.1 (ho.1.2.2.2.1.mono fun x hx => ?_)
      rcases mem_insert.mp (hFsub hx) with e | hx'
      · exact absurd (by rw [← e]; exact hx) huF
      · exact (mem_erase.mp hx').2
    have e1 := hF.le_degIn huF
    have e2 := degIn_mono (G := G) hFsub u
    have e3 : degIn G (insert u (A.erase y)) u = degIn G (A.erase y) u := by
      rw [degIn_insert_self]
    have e4 := degIn_erase_add (G := G) hy hadj
    omega

/-! ### The same walk for a set that is only assumed not 6-colourable

Steps 1 and 2 of the proof of Rabern's theorem use criticality only to make vertices into holes.
Here they are repeated for a set `F` that is not 6-colourable and has a vertex whose removal leaves
it 6-colourable.  Holes are then vertices that can be removed, and the condition on triangles is
asked only of such vertices.  (The theorems with names ending in `R` are copies of the ones above
with this change.) -/

theorem Feas.not_colOn_left' {n : ℕ} (hU : ¬ ColOn G U n) (har : a + r = n)
    (hf : Feas G a r U h A R) : ¬ ColOn G (insert h A) a := fun hc => by
  have hc' := colOn_union_add hc hf.2.2.2.2
  rw [hf.left_union, har] at hc'
  exact hU hc'

theorem Feas.not_colOn_right' {n : ℕ} (hU : ¬ ColOn G U n) (har : a + r = n)
    (hf : Feas G a r U h A R) : ¬ ColOn G (insert h R) r := fun hc => by
  have hc' := colOn_union_add hf.2.2.2.1 hc
  rw [hf.union_right, har] at hc'
  exact hU hc'

theorem Feas.le_left' {n : ℕ} (hU : ¬ ColOn G U n) (har : a + r = n) (hf : Feas G a r U h A R) :
    a ≤ degIn G A h := by
  by_contra hlt
  refine hf.not_colOn_left' hU har (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_left]
    exact hf.2.2.2.1
  · rw [degIn_insert_self]
    exact not_le.mp hlt

theorem Feas.le_right' {n : ℕ} (hU : ¬ ColOn G U n) (har : a + r = n) (hf : Feas G a r U h A R) :
    r ≤ degIn G R h := by
  by_contra hlt
  refine hf.not_colOn_right' hU har (colOn_of_degIn_lt (v := h) ?_ ?_)
  · rw [erase_insert hf.notMem_right]
    exact hf.2.2.2.2
  · rw [degIn_insert_self]
    exact not_le.mp hlt

/-- Without the hole the set is colourable. -/
theorem Feas.colOn_erase (hf : Feas G a r U h A R) : ColOn G (U.erase h) (a + r) := by
  have hc := colOn_union_add hf.2.2.2.1 hf.2.2.2.2
  rw [hf.2.1] at hc
  exact hc

theorem Opt.six_le (hU : ¬ ColOn G U 6) (ho : Opt G 3 3 U h A R) : 6 ≤ degIn G U h := by
  have h1 := ho.1.le_left' hU rfl
  have h2 := ho.1.le_right' hU rfl
  have h3 := ho.1.degIn_hole
  omega

theorem exists_opt' {n : ℕ} (hU : ∃ v ∈ U, ColOn G (U.erase v) n) (har : a + r = n) :
    ∃ h A R, Opt G a r U h A R := by
  classical
  obtain ⟨h, hh, hc⟩ := hU
  have h8 : ColOn G (U.erase h) (a + r) := by rw [har]; exact hc
  obtain ⟨A, R, hAR, hdis, hA, hR⟩ := colOn_split (a := a) (r := r) h8
  let s : Finset (V × Finset V × Finset V) :=
    univ.filter fun t => Feas G a r U t.1 t.2.1 t.2.2
  have hne : s.Nonempty := ⟨(h, A, R), mem_filter.mpr ⟨mem_univ _, hh, hAR, hdis, hA, hR⟩⟩
  obtain ⟨t, ht, hmin⟩ :=
    exists_min_image s (fun t => (e2 G t.2.1 : ℤ) + (e2 G t.2.2 : ℤ)) hne
  refine ⟨t.1, t.2.1, t.2.2, (mem_filter.mp ht).2, fun h' A' R' hf => ?_⟩
  exact hmin (h', A', R') (mem_filter.mpr ⟨mem_univ _, hf⟩)

/-- **A tight side with three colours.**  If the hole has exactly three neighbours in `A`, it lies
in a 4-clique inside `A + h` whose vertices have no further neighbour in `A + h`, and every vertex
of that clique is the hole of an optimal state with the same `R`. -/
theorem tight_k4R {n : ℕ} (hU : ¬ ColOn G U n) (har : 3 + r = n) (ho : Opt G 3 r U h A R)
    (h3 : degIn G A h = 3) :
    ∃ Q ⊆ insert h A, h ∈ Q ∧ G.IsNClique 4 Q ∧ (∀ v ∈ Q, degIn G (insert h A) v = 3) ∧
      ∀ v ∈ Q, Opt G 3 r U v ((insert h A).erase v) R := by
  have hA : ColOn G A 3 := ho.1.2.2.2.1
  obtain ⟨Q, hQJ, hhQ, hQ, hdeg⟩ := tight_clique (k := 3) le_rfl (mem_insert_self h A)
    (ho.1.not_colOn_left' hU har)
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
theorem low_double_k4_of_tightR {F : Finset V} (hF : ¬ ColOn G F 6)
    (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {x : V} {X1 X2 : Finset V} (ho : Opt G 3 3 F x X1 X2) (h3 : degIn G X1 x = 3) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G 3 3 F y Y1 Y2 ∧ degIn G F y = 6 ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique 4 Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = 3) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique 4 Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = 3) := by
  obtain ⟨Q, hQJ, -, hQ, hdeg, hopt⟩ := tight_k4R hF rfl ho h3
  have hQF : Q ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left X2 (hQJ hw)
  obtain ⟨v, hvQ, hv6⟩ : ∃ v ∈ Q, degIn G F v = 6 := by
    by_contra hno
    push Not at hno
    have h7 : ∀ v ∈ Q, degIn G F v = 7 := by
      intro v hv
      have a1 := hΔ v (hQF hv)
      have a2 := (hopt v hv).six_le hF
      have a3 := hno v hv
      omega
    obtain ⟨p, q, s, hp, hq, hs, hpq, hps, hqs⟩ :=
      Finset.two_lt_card_iff.mp (by rw [hQ.2]; norm_num)
    exact hT p (hQF hp) q (hQF hq) s (hQF hs) (hQ.1 (mem_coe.mpr hp) (mem_coe.mpr hq) hpq)
      (hQ.1 (mem_coe.mpr hq) (mem_coe.mpr hs) hqs) (hQ.1 (mem_coe.mpr hp) (mem_coe.mpr hs) hps)
      (hopt p hp).1.colOn_erase (hopt q hq).1.colOn_erase (hopt s hs).1.colOn_erase (h7 p hp) (h7 q hq) (h7 s hs)
  have hov := hopt v hvQ
  have hdv : degIn G ((insert x X1).erase v) v = 3 := by
    rw [degIn_erase_self]
    exact hdeg v hvQ
  have hsum := hov.1.degIn_hole
  have h3' : degIn G X2 v = 3 := by
    have a1 := hov.1.le_right' hF rfl
    omega
  obtain ⟨Q2, hQ2J, hvQ2, hQ2, hdeg2, -⟩ := tight_k4R hF rfl hov.symm h3'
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
theorem exists_low_double_k4R {F : Finset V} (hF : ¬ ColOn G F 6)
    (hrem : ∃ v ∈ F, ColOn G (F.erase v) 6)
    (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G 3 3 F y Y1 Y2 ∧ degIn G F y = 6 ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique 4 Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = 3) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique 4 Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = 3) := by
  obtain ⟨x, X1, X2, ho⟩ := exists_opt' (a := 3) (r := 3) hrem rfl
  have h1 := ho.1.le_left' hF rfl
  have h2 := ho.1.le_right' hF rfl
  have hsum := ho.1.degIn_hole
  have h7 := hΔ x ho.1.1
  rcases Nat.lt_or_ge 3 (degIn G X1 x) with hgt | hle
  · have h3 : degIn G X2 x = 3 := by omega
    obtain ⟨y, Y1, Y2, hoy, h6, c1, c2⟩ := low_double_k4_of_tightR hF hΔ hT ho.symm h3
    exact ⟨y, Y2, Y1, hoy.symm, h6, c2, c1⟩
  · have h3 : degIn G X1 x = 3 := by omega
    exact low_double_k4_of_tightR hF hΔ hT ho h3

/-- A 4-clique of `F` has a vertex of degree six other than any given one of its vertices. -/
theorem exists_low_of_k4R {F : Finset V} (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {Q : Finset V} (hQF : Q ⊆ F) (hQ : G.IsNClique 4 Q) (hge : ∀ v ∈ Q, 6 ≤ degIn G F v)
    (hrm : ∀ v ∈ Q, ColOn G (F.erase v) 6) {g : V} (hg : g ∈ Q) :
    ∃ v ∈ Q, v ≠ g ∧ degIn G F v = 6 := by
  by_contra hno
  have h7 : ∀ v ∈ Q.erase g, degIn G F v = 7 := by
    intro v hv
    obtain ⟨hvg, hvQ⟩ := mem_erase.mp hv
    have a1 := hΔ v (hQF hvQ)
    have a2 := hge v hvQ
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
    (hrm p hpQ) (hrm q hqQ) (hrm s hsQ) (h7 p hp) (h7 q hq) (h7 s hs)

/-- What a walk of low holes has left behind.  The current state is `(g; X, W)`: the walk came from
`W` and goes on into `X`.  `S` holds the vertices visited so far (the hole excepted), `P` the earlier
holes, `T2` the triangle of the first hole `y` on the side the walk did not enter. -/
structure TrailR (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (y : V) (T2 : Finset V)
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
theorem trail_stepR {F : Finset V} (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = 6)
    (hstat : ∀ c ∈ T2, degIn G F c = 6 → ∀ z ∈ T1, ¬ G.Adj c z)
    {g : V} {X W S P : Finset V} (tr : TrailR G F y T2 g X W S P) :
    ∃ (g' : V) (X' W' S' P' : Finset V), TrailR G F y T2 g' X' W' S' P' ∧ S.card < S'.card := by
  have ho := tr.opt
  have hdisj : ∀ x, x ∈ X → x ∈ W → False := fun x hx hw =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx hw
  have hgX : g ∉ X := ho.1.notMem_left
  have hgW : g ∉ W := ho.1.notMem_right
  have h1 := ho.1.le_left' hF rfl
  have h2 := ho.1.le_right' hF rfl
  have hsum := ho.1.degIn_hole
  have hlow := tr.low
  have h3 : degIn G X g = 3 := by omega
  obtain ⟨Q, hQJ, hgQ, hQ, hdeg, hopt⟩ := tight_k4R hF rfl ho h3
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
        obtain ⟨Q', hQ'J, hcQ', hQ', hdeg', -⟩ := tight_k4R hF rfl hoc.symm hWc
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
  obtain ⟨g', hg'Q, hg'g, hg'6⟩ := exists_low_of_k4R hF hΔ hT hQF hQ (fun v hv => (hopt v hv).six_le hF)
    (fun v hv => (hopt v hv).1.colOn_erase) hgQ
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
theorem trail_falseR {F : Finset V} (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = 6)
    (hstat : ∀ c ∈ T2, degIn G F c = 6 → ∀ z ∈ T1, ¬ G.Adj c z) :
    ∀ (n : ℕ) (g : V) (X W S P : Finset V), TrailR G F y T2 g X W S P →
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
    obtain ⟨g', X', W', S', P', tr', hlt⟩ := trail_stepR hF hΔ hT hyN hT2y hT2c hT2low hstat tr
    exact ih g' X' W' S' P' tr' (by omega)

/-- A low neighbour of a low hole has a neighbour among the hole's neighbours on the other side. -/
theorem low_has_nbrR {F : Finset V} (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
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
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = 3 := by omega
  have h32 : degIn G Y2 y = 3 := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, hopt2⟩ := tight_k4R hF rfl ho.symm h32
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
    obtain ⟨c, hcQ, hcy, hc6⟩ := exists_low_of_k4R hF hΔ hT hQ2F hQ2 (fun v hv => (hopt2 v hv).six_le hF)
      (fun v hv => (hopt2 v hv).1.colOn_erase) hyQ2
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
    obtain ⟨Qc, hQcJ, hcQc, hQc, hdegc, -⟩ := tight_k4R hF rfl hoc.symm h3c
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
  have tr : TrailR G F y (Q2.erase y) b Y2 ((insert y Y1).erase b)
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
  exact trail_falseR hF hΔ hT hyN hT2y hT2c hT2low hstat F.card b _ _ _ _ tr (Nat.le_add_left _ _)

/-- A low neighbour of a low hole is adjacent to every neighbour of the hole on the other side. -/
theorem low_joinedR {F : Finset V} (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Y1 Y2 : Finset V} (ho : Opt G 3 3 F y Y1 Y2) (hy : degIn G F y = 6)
    {b : V} (hb : b ∈ Y1) (hyb : G.Adj y b) (hb6 : degIn G F b = 6) :
    ∀ t ∈ Y2, G.Adj y t → G.Adj b t := by
  intro t ht hyt
  obtain ⟨t0, ht0, hyt0, hbt0⟩ := low_has_nbrR hF hΔ hT ho hy hb hyb hb6
  by_cases htt : t0 = t
  · rw [← htt]; exact hbt0
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = 3 := by omega
  have h32 : degIn G Y2 y = 3 := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, -⟩ := tight_k4R hF rfl ho.symm h32
  have hbQ1 : b ∈ Q1 := closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 (mem_insert_of_mem hb) hyb
  have hob := hopt1 b hbQ1
  have hdb : degIn G ((insert y Y1).erase b) b = 3 := by
    rw [degIn_erase_self]; exact hdeg1 b hbQ1
  have hsumb := hob.1.degIn_hole
  have h3b : degIn G Y2 b = 3 := by omega
  obtain ⟨Qb, hQbJ, hbQb, hQb, hdegb, -⟩ := tight_k4R hF rfl hob.symm h3b
  have ht0Q2 : t0 ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht0) hyt0
  have htQ2 : t ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht) hyt
  have ht0Qb : t0 ∈ Qb := closed_of_k4 hQbJ hQb hdegb hbQb (mem_insert_of_mem ht0) hbt0
  have htQb : t ∈ Qb := closed_of_k4 hQbJ hQb hdegb ht0Qb (mem_insert_of_mem ht)
    (hQ2.1 (mem_coe.mpr ht0Q2) (mem_coe.mpr htQ2) htt)
  have hbt : b ≠ t := fun e => Finset.disjoint_left.mp ho.1.2.2.1 hb (by rw [e]; exact ht)
  exact hQb.1 (mem_coe.mpr hbQb) (mem_coe.mpr htQb) hbt

/-- **The main lemma for a set that is only not 6-colourable.**  Let `F` be not 6-colourable, with a
vertex whose removal leaves it 6-colourable, all degrees at most seven, and no three pairwise
adjacent vertices of degree seven each of whose removal leaves `F` 6-colourable.  Then there are a
vertex `y` of degree six and two 4-cliques meeting in `y` alone, all of whose vertices can be
removed, such that every vertex of degree six in them is adjacent to every other vertex of them. -/
theorem exists_low_joinedR {F : Finset V} (hF : ¬ ColOn G F 6)
    (hrem : ∃ v ∈ F, ColOn G (F.erase v) 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    ∃ (y : V) (Q1 Q2 : Finset V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ F ∧ Q2 ⊆ F ∧ Q1 ∩ Q2 = {y} ∧
      G.IsNClique 4 Q1 ∧ G.IsNClique 4 Q2 ∧ degIn G F y = 6 ∧
      (∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) 6) ∧
      ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t := by
  obtain ⟨y, Y1, Y2, ho, hy6, -, -⟩ := exists_low_double_k4R hF hrem hΔ hT
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = 3 := by omega
  have h32 : degIn G Y2 y = 3 := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, -, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, -, hopt2⟩ := tight_k4R hF rfl ho.symm h32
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
    exact low_joinedR hF hΔ hT ho hy6 ((mem_insert.mp (hQ1J hb)).resolve_left hby)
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
    exact low_joinedR hF hΔ hT ho.symm hy6 ((mem_insert.mp (hQ2J hc)).resolve_left hcy)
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
  · intro v hv
    rcases mem_union.mp hv with hv1 | hv2
    · exact (hopt1 v hv1).1.colOn_erase
    · exact (hopt2 v hv2).1.colOn_erase
  · intro b hb hb6 t ht hbt
    rcases mem_union.mp hb with hb1 | hb2
    · rcases mem_union.mp ht with ht1 | ht2
      · exact hQ1.1 (mem_coe.mpr hb1) (mem_coe.mpr ht1) hbt
      · exact key1 b hb1 hb6 t ht2 hbt
    · rcases mem_union.mp ht with ht1 | ht2
      · exact key2 b hb2 hb6 t ht1 hbt
      · exact hQ2.1 (mem_coe.mpr hb2) (mem_coe.mpr ht2) hbt

/-- **The two shapes of the obstruction to `K₇`, both made of vertices that can be moved.**  In a
graph with no `K₇`, at an optimal `(6, 2)` state, write `J = A + h`.  Either three pairwise adjacent
vertices of `J` have seven neighbours in `J` each and each can be removed (`J` minus it is
6-colourable), or there are two 4-cliques of `J` meeting in a vertex `y` of degree six, all of whose
vertices can be removed, whose vertices of degree six are adjacent to all others, with two
non-adjacent vertices `u`, `w` of degree seven, one in each clique. -/
theorem Opt.six_two_shapes (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9) (hK : G.CliqueFree 7)
    (ho : Opt G 6 2 U h A R) :
    (∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
        ColOn G ((insert h A).erase x) 6 ∧ ColOn G ((insert h A).erase y) 6 ∧
        ColOn G ((insert h A).erase z) 6 ∧ degIn G (insert h A) x = 7 ∧
        degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7) ∨
      ∃ (y : V) (Q1 Q2 : Finset V) (u w : V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ insert h A ∧
        Q2 ⊆ insert h A ∧ Q1 ∩ Q2 = {y} ∧ G.IsNClique 4 Q1 ∧ G.IsNClique 4 Q2 ∧
        degIn G (insert h A) y = 6 ∧ (∀ v ∈ Q1 ∪ Q2, ColOn G ((insert h A).erase v) 6) ∧
        (∀ b ∈ Q1 ∪ Q2, degIn G (insert h A) b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t) ∧
        u ∈ Q1 ∧ w ∈ Q2 ∧ u ≠ w ∧ ¬ G.Adj u w ∧ degIn G (insert h A) u = 7 ∧
        degIn G (insert h A) w = 7 := by
  by_cases hex : ∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A, G.Adj x y ∧ G.Adj y z ∧
      G.Adj x z ∧ ColOn G ((insert h A).erase x) 6 ∧ ColOn G ((insert h A).erase y) 6 ∧
      ColOn G ((insert h A).erase z) 6 ∧ degIn G (insert h A) x = 7 ∧
      degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7
  · exact Or.inl hex
  right
  have hF : ¬ ColOn G (insert h A) 6 := ho.1.not_colOn_left hU rfl
  have hrem : ∃ v ∈ insert h A, ColOn G ((insert h A).erase v) 6 :=
    ⟨h, mem_insert_self h A, by rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1⟩
  have hΔJ : ∀ u ∈ insert h A, degIn G (insert h A) u ≤ 7 := fun u hu =>
    ho.six_two_degIn_J_le hU hΔ hu
  have hT : ∀ x ∈ insert h A, ∀ y ∈ insert h A, ∀ z ∈ insert h A, G.Adj x y → G.Adj y z →
      G.Adj x z → ColOn G ((insert h A).erase x) 6 → ColOn G ((insert h A).erase y) 6 →
      ColOn G ((insert h A).erase z) 6 → degIn G (insert h A) x = 7 →
      degIn G (insert h A) y = 7 → degIn G (insert h A) z = 7 → False :=
    fun x hx y hy z hz a1 a2 a3 c1 c2 c3 e1 e2' e3 =>
      hex ⟨x, hx, y, hy, z, hz, a1, a2, a3, c1, c2, c3, e1, e2', e3⟩
  obtain ⟨y, Q1, Q2, hyQ1, hyQ2, hQ1F, hQ2F, hint, hQ1, hQ2, hy6, hrm, hjoin⟩ :=
    exists_low_joinedR hF hrem hΔJ hT
  by_cases hall : ∀ u ∈ Q1, ∀ w ∈ Q2, u ≠ w → G.Adj u w
  · exfalso
    have hZc : G.IsClique ((Q1 ∪ Q2 : Finset V) : Set V) := by
      intro p hp q hq hpq
      rcases mem_union.mp (mem_coe.mp hp) with hp1 | hp2
      · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
        · exact hQ1.1 (mem_coe.mpr hp1) (mem_coe.mpr hq1) hpq
        · exact hall p hp1 q hq2 hpq
      · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
        · exact (hall q hq1 p hp2 (Ne.symm hpq)).symm
        · exact hQ2.1 (mem_coe.mpr hp2) (mem_coe.mpr hq2) hpq
    have hcard : (Q1 ∪ Q2).card = 7 := by
      have e1 := card_union_add_card_inter Q1 Q2
      rw [hint, card_singleton, hQ1.2, hQ2.2] at e1
      omega
    exact hK (Q1 ∪ Q2) ⟨hZc, hcard⟩
  · push Not at hall
    obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hall
    have hdeg7 : ∀ v ∈ Q1 ∪ Q2, degIn G (insert h A) v ≠ 6 → degIn G (insert h A) v = 7 :=
      fun v hv hne => by
        have hvJ : v ∈ insert h A := (mem_union.mp hv).elim (fun h1 => hQ1F h1) (fun h2 => hQ2F h2)
        have a1 := hΔJ v hvJ
        have a2 : 6 ≤ degIn G (insert h A) v := by
          by_contra hlt
          exact hF (colOn_of_degIn_lt (hrm v hv) (not_le.mp hlt))
        omega
    have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
    have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
    have hu7 := hdeg7 u huZ (fun h6 => hnadj (hjoin u huZ h6 w hwZ huw))
    have hw7 := hdeg7 w hwZ (fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm)
    exact ⟨y, Q1, Q2, u, w, hyQ1, hyQ2, hQ1F, hQ2F, hint, hQ1, hQ2, hy6, hrm, hjoin, hu, hw, huw,
      hnadj, hu7, hw7⟩

/-- **`K₇`, or one of two shapes made of movable vertices.**  If every degree is at most nine and `G`
is not 8-colourable, then `G` contains a `K₇`, or some 8-critical set has at every optimal `(6, 2)`
state one of the two shapes of `Opt.six_two_shapes`. -/
theorem k7_or_movable (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 7 Q) ∨
      ∃ U : Finset V, Crit G 8 U ∧ ∀ (h : V) (A R : Finset V), Opt G 6 2 U h A R →
        (∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A, G.Adj x y ∧ G.Adj y z ∧
          G.Adj x z ∧ ColOn G ((insert h A).erase x) 6 ∧ ColOn G ((insert h A).erase y) 6 ∧
          ColOn G ((insert h A).erase z) 6 ∧ degIn G (insert h A) x = 7 ∧
          degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7) ∨
        ∃ (y : V) (Q1 Q2 : Finset V) (u w : V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ insert h A ∧
          Q2 ⊆ insert h A ∧ Q1 ∩ Q2 = {y} ∧ G.IsNClique 4 Q1 ∧ G.IsNClique 4 Q2 ∧
          degIn G (insert h A) y = 6 ∧ (∀ v ∈ Q1 ∪ Q2, ColOn G ((insert h A).erase v) 6) ∧
          (∀ b ∈ Q1 ∪ Q2, degIn G (insert h A) b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t) ∧
          u ∈ Q1 ∧ w ∈ Q2 ∧ u ≠ w ∧ ¬ G.Adj u w ∧ degIn G (insert h A) u = 7 ∧
          degIn G (insert h A) w = 7 := by
  rcases Classical.em (∃ Q : Finset V, G.IsNClique 7 Q) with hQ | hQ
  · exact Or.inl hQ
  · right
    have hK : G.CliqueFree 7 := fun Q hQ' => hQ ⟨Q, hQ'⟩
    rw [← colOn_univ_iff] at hno
    obtain ⟨U, -, hU⟩ := exists_crit univ hno
    exact ⟨U, hU, fun h A R ho => ho.six_two_shapes hU hΔ hK⟩

/-! ### Rabern's theorem at seven colours for removable vertices

The frame of `Opt.six_two_shapes` is excluded: merging its two non-adjacent vertices and removing
the other five vertices of the frame gives a smaller set to which the statement applies again, and
vertices found there can be removed in the original set as well. -/

/-- Recolouring: if `v` can be removed and the colour of its neighbour `o` is used by no other
neighbour of `v`, then `o` can be removed. -/
theorem colOn_erase_of_unique {J : Finset V} {v o : V} (hv : v ∈ J) (ho : o ∈ J) (hvo : v ≠ o)
    {c : V → ℕ} (hlt : ∀ x ∈ J.erase v, c x < 6)
    (hne : ∀ p ∈ J.erase v, ∀ q ∈ J.erase v, G.Adj p q → c p ≠ c q)
    (huniq : ∀ x ∈ J, x ≠ o → G.Adj v x → c x ≠ c o) : ColOn G (J.erase o) 6 := by
  refine ⟨fun z => if z = v then c o else c z, ?_, ?_⟩
  · intro z hz
    show (if z = v then c o else c z) < 6
    by_cases hzv : z = v
    · rw [if_pos hzv]; exact hlt o (mem_erase.mpr ⟨Ne.symm hvo, ho⟩)
    · rw [if_neg hzv]; exact hlt z (mem_erase.mpr ⟨hzv, (mem_erase.mp hz).2⟩)
  · intro p hp q hq hpq
    show (if p = v then c o else c p) ≠ (if q = v then c o else c q)
    obtain ⟨hpo, hpJ⟩ := mem_erase.mp hp
    obtain ⟨hqo, hqJ⟩ := mem_erase.mp hq
    by_cases hpv : p = v
    · have hqv : q ≠ v := fun e => G.ne_of_adj hpq (by rw [hpv, e])
      rw [if_pos hpv, if_neg hqv]
      rw [hpv] at hpq
      exact (huniq q hqJ hqo hpq).symm
    · by_cases hqv : q = v
      · rw [if_neg hpv, if_pos hqv]
        rw [hqv] at hpq
        exact huniq p hpJ hpo hpq.symm
      · rw [if_neg hpv, if_neg hqv]
        exact hne p (mem_erase.mpr ⟨hpv, hpJ⟩) q (mem_erase.mpr ⟨hqv, hqJ⟩) hpq

theorem removable_of_twin {J : Finset V} {o1 o2 : V} (h1 : o1 ∈ J) (h2 : o2 ∈ J)
    (hadj : G.Adj o1 o2) (hrem : ColOn G (J.erase o1) 6)
    (hall : ∀ x ∈ J, x ≠ o2 → G.Adj o1 x → G.Adj x o2) : ColOn G (J.erase o2) 6 := by
  obtain ⟨c, hlt, hne⟩ := hrem
  exact colOn_erase_of_unique h1 h2 (G.ne_of_adj hadj) hlt hne (fun x hx hxo hax =>
    hne x (mem_erase.mpr ⟨(G.ne_of_adj hax).symm, hx⟩) o2
      (mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, h2⟩) (hall x hx hxo hax))

/-- A removable vertex with at most four neighbours in `Z`, whose other neighbours are pairwise
adjacent, has a removable neighbour outside `Z`. -/
theorem exists_removable_outside {J Z : Finset V} (hJ : ¬ ColOn G J 6) {u : V} (hu : u ∈ J)
    (hrem : ColOn G (J.erase u) 6) (hdZ : degIn G Z u ≤ 4)
    (hcl : ∀ p ∈ anchors G (J \ Z) u, ∀ q ∈ anchors G (J \ Z) u, p ≠ q → G.Adj p q) :
    ∃ o ∈ anchors G (J \ Z) u, ColOn G (J.erase o) 6 := by
  obtain ⟨c, hlt, hne⟩ := hrem
  by_contra hno
  have hd : (anchors G Z u).card ≤ 4 := hdZ
  have hS4 : ((anchors G Z u).image c).card ≤ 4 := le_trans card_image_le hd
  have hin : ∀ x ∈ J, G.Adj u x → c x ∈ (anchors G Z u).image c := by
    intro x hx hax
    by_cases hxZ : x ∈ Z
    · exact mem_image_of_mem c (mem_anchors.mpr ⟨hxZ, hax⟩)
    · have hxO : x ∈ anchors G (J \ Z) u := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hx, hxZ⟩, hax⟩
      by_contra hnot
      refine hno ⟨x, hxO, colOn_erase_of_unique hu hx (G.ne_of_adj hax) hlt hne ?_⟩
      intro z hz hzx haz
      by_cases hzZ : z ∈ Z
      · intro e
        exact hnot (by rw [← e]; exact mem_image_of_mem c (mem_anchors.mpr ⟨hzZ, haz⟩))
      · have hzO : z ∈ anchors G (J \ Z) u := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hz, hzZ⟩, haz⟩
        exact hne z (mem_erase.mpr ⟨(G.ne_of_adj haz).symm, hz⟩) x
          (mem_erase.mpr ⟨(G.ne_of_adj hax).symm, hx⟩) (hcl z hzO x hxO hzx)
  obtain ⟨k, hk, hkS⟩ : ∃ k ∈ range 6, k ∉ (anchors G Z u).image c := by
    by_contra hcon
    have hsub : range 6 ⊆ (anchors G Z u).image c := fun k hk => by
      by_contra hk'
      exact hcon ⟨k, hk, hk'⟩
    have h6 := card_le_card hsub
    rw [card_range] at h6
    omega
  refine hJ ⟨fun z => if z = u then k else c z, ?_, ?_⟩
  · intro z hz
    show (if z = u then k else c z) < 6
    by_cases hzu : z = u
    · rw [if_pos hzu]; exact mem_range.mp hk
    · rw [if_neg hzu]; exact hlt z (mem_erase.mpr ⟨hzu, hz⟩)
  · intro p hp q hq hpq
    show (if p = u then k else c p) ≠ (if q = u then k else c q)
    by_cases hpu : p = u
    · have hqu : q ≠ u := fun e => G.ne_of_adj hpq (by rw [hpu, e])
      rw [if_pos hpu, if_neg hqu]
      rw [hpu] at hpq
      exact fun e => hkS (by rw [e]; exact hin q hq hpq)
    · by_cases hqu : q = u
      · rw [if_neg hpu, if_pos hqu]
        rw [hqu] at hpq
        exact fun e => hkS (by rw [← e]; exact hin p hp hpq.symm)
      · rw [if_neg hpu, if_neg hqu]
        exact hne p (mem_erase.mpr ⟨hpu, hp⟩) q (mem_erase.mpr ⟨hqu, hq⟩) hpq

/-- With seven neighbours in all, the seven named ones are all of them. -/
theorem nbr_of_seven {S A B : Finset V} {v s t : V} (hA : A ⊆ S) (hB : B ⊆ S) (hs : s ∈ S)
    (ht : t ∈ S) (hAB : Disjoint A B) (hAc : A.card = 2) (hBc : B.card = 3) (htA : t ∉ A)
    (htB : t ∉ B) (hsA : s ∉ A) (hsB : s ∉ B) (hst : s ≠ t) (hadjA : ∀ x ∈ A, G.Adj v x)
    (hadjB : ∀ x ∈ B, G.Adj v x) (hvs : G.Adj v s) (hvt : G.Adj v t) (hle : degIn G S v ≤ 7) :
    ∀ x ∈ S, G.Adj v x → x = s ∨ x = t ∨ x ∈ A ∨ x ∈ B := by
  have hsub : insert s (insert t (A ∪ B)) ⊆ anchors G S v := by
    intro x hx
    rcases mem_insert.mp hx with e | hx
    · rw [e]; exact mem_anchors.mpr ⟨hs, hvs⟩
    · rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_anchors.mpr ⟨ht, hvt⟩
      · rcases mem_union.mp hx with hx | hx
        · exact mem_anchors.mpr ⟨hA hx, hadjA x hx⟩
        · exact mem_anchors.mpr ⟨hB hx, hadjB x hx⟩
  have h1 : t ∉ A ∪ B := fun h' => (mem_union.mp h').elim htA htB
  have h2 : s ∉ insert t (A ∪ B) := fun h' => (mem_insert.mp h').elim hst
    (fun h'' => (mem_union.mp h'').elim hsA hsB)
  have c1 : (insert s (insert t (A ∪ B))).card = (insert t (A ∪ B)).card + 1 :=
    card_insert_of_notMem h2
  have c2 : (insert t (A ∪ B)).card = (A ∪ B).card + 1 := card_insert_of_notMem h1
  have c3 : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hAB
  have c4 : degIn G S v = (anchors G S v).card := rfl
  have heq := eq_of_subset_of_card_le hsub (by omega)
  intro x hx hax
  have hxa : x ∈ anchors G S v := mem_anchors.mpr ⟨hx, hax⟩
  rw [← heq] at hxa
  rcases mem_insert.mp hxa with e | hxa
  · exact Or.inl e
  · rcases mem_insert.mp hxa with e | hxa
    · exact Or.inr (Or.inl e)
    · rcases mem_union.mp hxa with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- A triangle `O` each of whose vertices is adjacent to `s`, `t` and the three vertices of `B`,
with one removable vertex, is a triangle of removable vertices of degree seven. -/
theorem block_false {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {O B : Finset V} {s t : V} (hOF : O ⊆ F) (hBF : B ⊆ F) (hs : s ∈ F) (ht : t ∈ F)
    (hst : s ≠ t) (hO3 : O.card = 3) (hB3 : B.card = 3) (hOB : Disjoint O B) (hsO : s ∉ O)
    (hsB : s ∉ B) (htO : t ∉ O) (htB : t ∉ B) (hOO : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → G.Adj p q)
    (hOBadj : ∀ p ∈ O, ∀ q ∈ B, G.Adj p q) (hOs : ∀ p ∈ O, G.Adj p s)
    (hOt : ∀ p ∈ O, G.Adj p t) (hone : ∃ o ∈ O, ColOn G (F.erase o) 6) : False := by
  have hdis : ∀ p, Disjoint (O.erase p) B := fun p =>
    Finset.disjoint_left.mpr fun x hx hx' => Finset.disjoint_left.mp hOB (mem_erase.mp hx).2 hx'
  have hc2 : ∀ p ∈ O, (O.erase p).card = 2 := fun p hp => by
    have e1 := card_erase_of_mem hp
    omega
  have hadjA : ∀ p ∈ O, ∀ x ∈ O.erase p, G.Adj p x := fun p hp x hx =>
    hOO p hp x (mem_erase.mp hx).2 (Ne.symm (mem_erase.mp hx).1)
  have h7 : ∀ p ∈ O, degIn G F p = 7 := fun p hp => by
    have hge := seven_le_degIn (G := G) (S := F) (A := O.erase p) (B := B) (v := p) (s := s)
      (t := t) (fun x hx => hOF (mem_erase.mp hx).2) hBF hs ht (hdis p) (hc2 p hp) hB3
      (fun h' => htO (mem_erase.mp h').2) htB (fun h' => hsO (mem_erase.mp h').2) hsB hst
      (hadjA p hp) (hOBadj p hp) (hOs p hp) (hOt p hp)
    have hle := hΔ p (hOF hp)
    omega
  have hnb : ∀ p ∈ O, ∀ x ∈ F, G.Adj p x → x = s ∨ x = t ∨ x ∈ O.erase p ∨ x ∈ B :=
    fun p hp => nbr_of_seven (fun x hx => hOF (mem_erase.mp hx).2) hBF hs ht (hdis p)
      (hc2 p hp) hB3 (fun h' => htO (mem_erase.mp h').2) htB
      (fun h' => hsO (mem_erase.mp h').2) hsB hst (hadjA p hp) (hOBadj p hp) (hOs p hp)
      (hOt p hp) (hΔ p (hOF hp))
  obtain ⟨o1, ho1, hr1⟩ := hone
  have hrem : ∀ p ∈ O, ColOn G (F.erase p) 6 := by
    intro p hp
    by_cases hpo : p = o1
    · rw [hpo]; exact hr1
    · refine removable_of_twin (hOF ho1) (hOF hp) (hOO o1 ho1 p hp (Ne.symm hpo)) hr1 ?_
      intro x hx hxp hax
      rcases hnb o1 ho1 x hx hax with e | e | hxO | hxB
      · rw [e]; exact (hOs p hp).symm
      · rw [e]; exact (hOt p hp).symm
      · exact hOO x (mem_erase.mp hxO).2 p hp hxp
      · exact (hOBadj p hp x hxB).symm
  obtain ⟨p, q, r', hp, hq, hr, hpq, hpr, hqr⟩ :=
    Finset.two_lt_card_iff.mp (by omega : 2 < O.card)
  exact hT p (hOF hp) q (hOF hq) r' (hOF hr) (hOO p hp q hq hpq) (hOO q hq r' hr hqr)
    (hOO p hp r' hr hpr) (hrem p hp) (hrem q hq) (hrem r' hr) (h7 p hp) (h7 q hq) (h7 r' hr)

/-- In the merged graph a critical set meets the seven vertices of the frame in `u` at most. -/
theorem frame_drop {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ 7) {Z : Finset V} (hZF : Z ⊆ F)
    (hjoin : ∀ b ∈ Z, degIn G F b = 6 → ∀ t ∈ Z, b ≠ t → G.Adj b t)
    {u w a c : V} (huZ : u ∈ Z) (hwZ : w ∈ Z) (haZ : a ∈ Z) (hcZ : c ∈ Z)
    (ha6 : degIn G F a = 6) (hc6 : degIn G F c = 6) (hac : a ≠ c) (hau : a ≠ u) (haw : a ≠ w)
    (hcu : c ≠ u) (hcw : c ≠ w) {Fs : Finset V} (hFsub : Fs ⊆ F.erase w)
    (hFs : Crit (merge G u w) 6 Fs) : ∀ v ∈ Z, v ≠ u → v ∉ Fs := by
  have hwF := hZF hwZ
  have hFsF : Fs ⊆ F := fun x hx => (mem_erase.mp (hFsub hx)).2
  have hwFs : w ∉ Fs := fun h' => (mem_erase.mp (hFsub h')).1 rfl
  have hlowout : ∀ l ∈ F, degIn G F l = 6 → G.Adj l u → G.Adj l w → l ∉ Fs := by
    intro l _ hl6 hlu hlw hl
    have e1 := hFs.le_degIn hl
    have e2 := degIn_merge_le_of_adj (G := G) (w := w) (S := Fs) hlu
    have e3 := degIn_mono (G := G) hFsub l
    have e4 := degIn_erase_add (G := G) hwF hlw
    omega
  have haFs : a ∉ Fs :=
    hlowout a (hZF haZ) ha6 (hjoin a haZ ha6 u huZ hau) (hjoin a haZ ha6 w hwZ haw)
  have hcFs : c ∉ Fs :=
    hlowout c (hZF hcZ) hc6 (hjoin c hcZ hc6 u huZ hcu) (hjoin c hcZ hc6 w hwZ hcw)
  intro v hvZ hvu hv
  have hvw : v ≠ w := fun e => hwFs (by rw [← e]; exact hv)
  by_cases h6 : degIn G F v = 6
  · exact hlowout v (hZF hvZ) h6 (hjoin v hvZ h6 u huZ hvu) (hjoin v hvZ h6 w hwZ hvw) hv
  · have hva : a ≠ v := fun e => h6 (by rw [← e]; exact ha6)
    have hvc : c ≠ v := fun e => h6 (by rw [← e]; exact hc6)
    have adja : G.Adj v a := (hjoin a haZ ha6 v hvZ hva).symm
    have adjc : G.Adj v c := (hjoin c hcZ hc6 v hvZ hvc).symm
    have e1 := hFs.le_degIn hv
    have e2 := degIn_merge_le (G := G) (u := u) (w := w) (v := v) (S := Fs) hvu hwFs
    have hsub : insert w Fs ⊆ (F.erase a).erase c := by
      intro x hx
      rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_erase.mpr ⟨Ne.symm hcw, mem_erase.mpr ⟨Ne.symm haw, hwF⟩⟩
      · exact mem_erase.mpr ⟨fun e => hcFs (by rw [← e]; exact hx),
          mem_erase.mpr ⟨fun e => haFs (by rw [← e]; exact hx), hFsF hx⟩⟩
    have e3 := degIn_mono (G := G) hsub v
    have e4 := degIn_erase_add (G := G) (S := F.erase a) (v := v) (x := c)
      (mem_erase.mpr ⟨Ne.symm hac, hZF hcZ⟩) adjc
    have e5 := degIn_erase_add (G := G) (S := F) (v := v) (x := a) (hZF haZ) adja
    have e6 := hΔ v (hZF hvZ)
    omega

/-- A colouring in the merged graph of what is left of `D` after removing the frame (except `u`)
gives a colouring of `D` in `G`. -/
theorem frame_lift {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ 7) {Z : Finset V} (hZF : Z ⊆ F)
    (hjoin : ∀ b ∈ Z, degIn G F b = 6 → ∀ t ∈ Z, b ≠ t → G.Adj b t)
    {u w a c : V} (huZ : u ∈ Z) (hwZ : w ∈ Z) (haZ : a ∈ Z) (hcZ : c ∈ Z)
    (ha6 : degIn G F a = 6) (hc6 : degIn G F c = 6) (hac : a ≠ c) (hau : a ≠ u) (haw : a ≠ w)
    (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    {D Ds : Finset V} (hD : D ⊆ F) (huD : u ∈ D) (hc : ColOn (merge G u w) Ds 6)
    (hsub : ∀ v ∈ D, v ≠ w → (v ∈ Z → v = u) → v ∈ Ds) : ColOn G D 6 := by
  by_contra hn
  have h1 : ¬ ColOn (merge G u w) (D.erase w) 6 := fun hc' =>
    hn (colOn_of_merge huD huw hnadj hc')
  obtain ⟨Fs, hFsub, hFs⟩ := exists_crit (G := merge G u w) (D.erase w) h1
  have hFsub' : Fs ⊆ F.erase w := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp (hFsub hx)).1, hD (mem_erase.mp (hFsub hx)).2⟩
  have hdrop := frame_drop hΔ hZF hjoin huZ hwZ haZ hcZ ha6 hc6 hac hau haw hcu hcw hFsub' hFs
  refine hFs.1 (hc.mono fun v hv => ?_)
  obtain ⟨hvw, hvD⟩ := mem_erase.mp (hFsub hv)
  exact hsub v hvD hvw (fun hvZ => by
    by_contra hvu
    exact hdrop v hvZ hvu hv)

/-- **Two non-adjacent vertices of the frame**, for removable vertices: a `K₇`, or their outside
neighbours are three and three, disjoint, and together a clique. -/
theorem gap_pairR {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      ¬ ColOn G' F' 6 → (∃ v ∈ F', ColOn G' (F'.erase v) 6) →
      (∀ v ∈ F', degIn G' F' v ≤ 7) →
      (∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', G'.Adj x y → G'.Adj y z → G'.Adj x z →
        ColOn G' (F'.erase x) 6 → ColOn G' (F'.erase y) 6 → ColOn G' (F'.erase z) 6 →
        degIn G' F' x = 7 → degIn G' F' y = 7 → degIn G' F' z = 7 → False) →
      ∃ Q ⊆ F', G'.IsNClique 7 Q)
    (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique 4 Q1) (hQ2 : G.IsNClique 4 Q2)
    (hrm : ∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) 6)
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (∃ Q ⊆ F, G.IsNClique 7 Q) ∨
      ((anchors G (F \ (Q1 ∪ Q2)) u).card = 3 ∧ (anchors G (F \ (Q1 ∪ Q2)) w).card = 3 ∧ Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) ∧
        ∀ p ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, ∀ q ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, p ≠ q → G.Adj p q) := by
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huF := hQ1F hu
  have hwF := hQ2F hw
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have hge : ∀ v ∈ Q1 ∪ Q2, 6 ≤ degIn G F v := fun v hv => by
    by_contra hlt
    exact hF (colOn_of_degIn_lt (hrm v hv) (not_le.mp hlt))
  have hu6 : degIn G F u ≠ 6 := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ 6 := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4R hF hΔ hT hQ1F hQ1
    (fun v hv => hge v (mem_union_left _ hv)) (fun v hv => hrm v (mem_union_left _ hv)) hy1
  obtain ⟨c, hcQ2, hcy, hc6⟩ := exists_low_of_k4R hF hΔ hT hQ2F hQ2
    (fun v hv => hge v (mem_union_right _ hv)) (fun v hv => hrm v (mem_union_right _ hv)) hy2
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hcZ : c ∈ Q1 ∪ Q2 := mem_union_right _ hcQ2
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hac : a ≠ c := fun e => hay (hnot12 a haQ1 (by rw [e]; exact hcQ2))
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have hcu : c ≠ u := fun e => hu6 (by rw [← e]; exact hc6)
  have hcw : c ≠ w := fun e => hw6 (by rw [← e]; exact hc6)
  have hcQ1 : c ∉ Q1 := fun h' => hcy (hnot12 c h' hcQ2)
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  have lift : ∀ (D Ds : Finset V), D ⊆ F → u ∈ D → ColOn (merge G u w) Ds 6 →
      (∀ v ∈ D, v ≠ w → (v ∈ Q1 ∪ Q2 → v = u) → v ∈ Ds) → ColOn G D 6 :=
    fun D Ds hD huD hc hs =>
      frame_lift hΔ hZF hjoin huZ hwZ haZ hcZ ha6 hc6 hac hau haw hcu hcw huw hnadj hD huD hc hs
  obtain ⟨Js, hJs⟩ : ∃ Js : Finset V, Js = insert u (F \ (Q1 ∪ Q2)) := ⟨_, rfl⟩
  have hmemJs : ∀ x, x ∈ Js ↔ x = u ∨ (x ∈ F ∧ x ∉ Q1 ∪ Q2) := fun x => by
    rw [hJs, mem_insert, mem_sdiff]
  have huJs : u ∈ Js := (hmemJs u).mpr (Or.inl rfl)
  have hJsF : Js ⊆ F := fun x hx => by
    rcases (hmemJs x).mp hx with e | ⟨hxF, -⟩
    · rw [e]; exact huF
    · exact hxF
  have hwJs : w ∉ Js := fun h' => by
    rcases (hmemJs w).mp h' with e | ⟨-, hwn⟩
    · exact huw e.symm
    · exact hwn hwZ
  have hJsO : ∀ x ∈ Js, x ≠ u → x ∈ F \ (Q1 ∪ Q2) := fun x hx hxu => by
    rcases (hmemJs x).mp hx with e | ⟨hxF, hxn⟩
    · exact absurd e hxu
    · exact mem_sdiff.mpr ⟨hxF, hxn⟩
  have hJs_not : ¬ ColOn (merge G u w) Js 6 := fun hc =>
    hF (lift F Js (Finset.Subset.refl F) huF hc (fun v hv _ hz => by
      by_cases hvZ : v ∈ Q1 ∪ Q2
      · exact (hmemJs v).mpr (Or.inl (hz hvZ))
      · exact (hmemJs v).mpr (Or.inr ⟨hv, hvZ⟩)))
  have hu_rem : ∃ v ∈ Js, ColOn (merge G u w) (Js.erase v) 6 := by
    refine ⟨u, huJs, ?_⟩
    obtain ⟨col, hlt, hne⟩ := hrm y (mem_union_left _ hy1)
    have hin : ∀ x ∈ Js.erase u, x ∈ F.erase y := fun x hx => by
      obtain ⟨hxu, hxJ⟩ := mem_erase.mp hx
      have hxO := mem_sdiff.mp (hJsO x hxJ hxu)
      exact mem_erase.mpr ⟨fun e => hxO.2 (by rw [e]; exact mem_union_left _ hy1), hxO.1⟩
    exact ⟨col, fun x hx => hlt x (hin x hx), fun p hp q hq hpq => hne p (hin p hp) q (hin q hq)
      ((merge_adj_of_ne (mem_erase.mp hp).1 (mem_erase.mp hq).1).mp hpq)⟩
  have hZu : 4 ≤ degIn G (Q1 ∪ Q2) u := by
    have hle : (insert c (Q1.erase u)).card ≤ degIn G (Q1 ∪ Q2) u :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hcZ
        · exact mem_union_left _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin c hcZ hc6 u huZ hcu).symm
        · exact hQ1.1 (mem_coe.mpr hu) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert c (Q1.erase u)).card = (Q1.erase u).card + 1 :=
      card_insert_of_notMem (fun h' => hcQ1 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hu
    have c3 := hQ1.2
    omega
  have hZw : 4 ≤ degIn G (Q1 ∪ Q2) w := by
    have hle : (insert a (Q2.erase w)).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact haZ
        · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
        · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hw
    have c3 := hQ2.2
    omega
  have e4 := degIn_sdiff_add (G := G) hZF u
  have e5 := degIn_sdiff_add (G := G) hZF w
  have e6 := hΔ u huF
  have e7 := hΔ w hwF
  have r1 : degIn G (F \ (Q1 ∪ Q2)) u = (anchors G (F \ (Q1 ∪ Q2)) u).card := rfl
  have r2 : degIn G (F \ (Q1 ∪ Q2)) w = (anchors G (F \ (Q1 ∪ Q2)) w).card := rfl
  have hOu3 : (anchors G (F \ (Q1 ∪ Q2)) u).card ≤ 3 := by omega
  have hOw3 : (anchors G (F \ (Q1 ∪ Q2)) w).card ≤ 3 := by omega
  have hanch : anchors (merge G u w) Js u ⊆ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w := by
    intro x hx
    obtain ⟨hxJ, hadj⟩ := mem_anchors.mp hx
    rw [merge_adj] at hadj
    obtain ⟨hne, hadj⟩ := hadj
    have hxO := hJsO x hxJ (Ne.symm hne)
    rcases hadj with h' | ⟨-, h'⟩ | ⟨e, -⟩
    · exact mem_union_left _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact mem_union_right _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact absurd e.symm hne
  have e2 := card_le_card hanch
  have e3 := card_union_le (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w)
  have r3 : degIn (merge G u w) Js u = (anchors (merge G u w) Js u).card := rfl
  have hdegu : degIn (merge G u w) Js u ≤ 6 := by omega
  have hdeg' : ∀ v ∈ Js, v ≠ u → degIn (merge G u w) Js v ≤ degIn G F v := fun v _ hvu =>
    le_trans (degIn_merge_le (G := G) hvu hwJs)
      (degIn_mono (G := G) (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hwF
        · exact hJsF hx) v)
  have hcardlt : Js.card < F.card := by
    have hsubw : Js ⊆ F.erase w := fun x hx =>
      mem_erase.mpr ⟨fun e => hwJs (by rw [← e]; exact hx), hJsF hx⟩
    have c1 := card_le_card hsubw
    have c2 := card_erase_of_mem hwF
    have c3 : 0 < F.card := card_pos.mpr ⟨w, hwF⟩
    omega
  obtain ⟨Q', hQ'sub, hQ'⟩ := ih (merge G u w) Js hcardlt hJs_not hu_rem
    (fun v hv => by
      by_cases hvu : v = u
      · rw [hvu]; omega
      · exact le_trans (hdeg' v hv hvu) (hΔ v (hJsF hv)))
    (fun x hx y' hy' z hz hxy hyz hxz cx cy cz dx dy dz => by
      have hxu : x ≠ u := fun e => by rw [e] at dx; omega
      have hyu : y' ≠ u := fun e => by rw [e] at dy; omega
      have hzu : z ≠ u := fun e => by rw [e] at dz; omega
      have up : ∀ v ∈ Js, v ≠ u → degIn (merge G u w) Js v = 7 → degIn G F v = 7 :=
        fun v hv hvu dv => by
          have a1 := hdeg' v hv hvu
          have a2 := hΔ v (hJsF hv)
          omega
      have rem : ∀ v ∈ Js, v ≠ u → ColOn (merge G u w) (Js.erase v) 6 →
          ColOn G (F.erase v) 6 := fun v _ hvu hcv =>
        lift (F.erase v) (Js.erase v) (erase_subset v F) (mem_erase.mpr ⟨Ne.symm hvu, huF⟩) hcv
          (fun t ht _ hz' => by
            obtain ⟨htv, htF⟩ := mem_erase.mp ht
            refine mem_erase.mpr ⟨htv, ?_⟩
            by_cases htZ : t ∈ Q1 ∪ Q2
            · exact (hmemJs t).mpr (Or.inl (hz' htZ))
            · exact (hmemJs t).mpr (Or.inr ⟨htF, htZ⟩))
      exact hT x (hJsF hx) y' (hJsF hy') z (hJsF hz) ((merge_adj_of_ne hxu hyu).mp hxy)
        ((merge_adj_of_ne hyu hzu).mp hyz) ((merge_adj_of_ne hxu hzu).mp hxz)
        (rem x hx hxu cx) (rem y' hy' hyu cy) (rem z hz hzu cz)
        (up x hx hxu dx) (up y' hy' hyu dy) (up z hz hzu dz))
  by_cases huQ : u ∈ Q'
  · right
    have hsubQ : Q'.erase u ⊆ anchors (merge G u w) Js u := fun x hx => by
      obtain ⟨hxu, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hQ'sub hxQ,
        hQ'.1 (mem_coe.mpr huQ) (mem_coe.mpr hxQ) (Ne.symm hxu)⟩
    have c1 := card_le_card (hsubQ.trans hanch)
    have c2 := card_erase_of_mem huQ
    have c3 := hQ'.2
    have hA : (anchors G (F \ (Q1 ∪ Q2)) u).card = 3 := by omega
    have hB : (anchors G (F \ (Q1 ∪ Q2)) w).card = 3 := by omega
    have hUc : (anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w).card = 6 := by omega
    have hdisjO : Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
      have e8 := card_union_add_card_inter (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w)
      omega
    have heq : Q'.erase u = anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w :=
      eq_of_subset_of_card_le (hsubQ.trans hanch) (by omega)
    refine ⟨hA, hB, hdisjO, fun p hp q hq hpq => ?_⟩
    rw [← heq] at hp hq
    obtain ⟨hpu, hpQ⟩ := mem_erase.mp hp
    obtain ⟨hqu, hqQ⟩ := mem_erase.mp hq
    exact (merge_adj_of_ne hpu hqu).mp (hQ'.1 (mem_coe.mpr hpQ) (mem_coe.mpr hqQ) hpq)
  · left
    refine ⟨Q', hQ'sub.trans hJsF, fun p hp q hq hpq => ?_, hQ'.2⟩
    exact (merge_adj_of_ne (fun e => huQ (by rw [← e]; exact mem_coe.mp hp))
      (fun e => huQ (by rw [← e]; exact mem_coe.mp hq))).mp (hQ'.1 hp hq hpq)

/-- The frame is impossible unless there is a `K₇`. -/
theorem gap_falseR {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      ¬ ColOn G' F' 6 → (∃ v ∈ F', ColOn G' (F'.erase v) 6) →
      (∀ v ∈ F', degIn G' F' v ≤ 7) →
      (∀ x ∈ F', ∀ y ∈ F', ∀ z ∈ F', G'.Adj x y → G'.Adj y z → G'.Adj x z →
        ColOn G' (F'.erase x) 6 → ColOn G' (F'.erase y) 6 → ColOn G' (F'.erase z) 6 →
        degIn G' F' x = 7 → degIn G' F' y = 7 → degIn G' F' z = 7 → False) →
      ∃ Q ⊆ F', G'.IsNClique 7 Q)
    (hF : ¬ ColOn G F 6) (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique 4 Q1) (hQ2 : G.IsNClique 4 Q2)
    (hrm : ∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) 6)
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = 6 → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ∃ Q ⊆ F, G.IsNClique 7 Q := by
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have huF := hQ1F hu
  have hwF := hQ2F hw
  have hge : ∀ v ∈ Q1 ∪ Q2, 6 ≤ degIn G F v := fun v hv => by
    by_contra hlt
    exact hF (colOn_of_degIn_lt (hrm v hv) (not_le.mp hlt))
  rcases gap_pairR ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu hw huw hnadj with
    hK | ⟨hA, hB, hdAB, hclAB⟩
  · exact hK
  have hu6 : degIn G F u ≠ 6 := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ 6 := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  have hu7 : degIn G F u = 7 := by
    have a1 := hΔ u huF
    have a2 := hge u huZ
    omega
  have hw7 : degIn G F w = 7 := by
    have a1 := hΔ w hwF
    have a2 := hge w hwZ
    omega
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4R hF hΔ hT hQ1F hQ1
    (fun v hv => hge v (mem_union_left _ hv)) (fun v hv => hrm v (mem_union_left _ hv)) hy1
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have huy : u ≠ y := fun e =>
    hnadj (hQ2.1 (mem_coe.mpr (by rw [e]; exact hy2)) (mem_coe.mpr hw) huw)
  obtain ⟨u', hu'Q1, hu'y, hu'a, hu'u⟩ : ∃ v ∈ Q1, v ≠ y ∧ v ≠ a ∧ v ≠ u := by
    have hpos : 0 < (((Q1.erase y).erase a).erase u).card := by
      have c1 := card_erase_of_mem hy1
      have c2 := card_erase_of_mem (mem_erase.mpr ⟨hay, haQ1⟩)
      have c3 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hau, mem_erase.mpr ⟨huy, hu⟩⟩)
      have c4 := hQ1.2
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hv1 := mem_erase.mp hv
    have hv2 := mem_erase.mp hv1.2
    have hv3 := mem_erase.mp hv2.2
    exact ⟨v, hv3.2, hv3.1, hv2.1, hv1.1⟩
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  have hu'Q2 : u' ∉ Q2 := fun h' => hu'y (hnot12 u' hu'Q1 h')
  have hu'Z : u' ∈ Q1 ∪ Q2 := mem_union_left _ hu'Q1
  have dZ : ∀ v, degIn G F v = 7 → (anchors G (F \ (Q1 ∪ Q2)) v).card = 3 →
      degIn G (Q1 ∪ Q2) v ≤ 4 := fun v h7 h3 => by
    have e := degIn_sdiff_add (G := G) hZF v
    have rr : degIn G (F \ (Q1 ∪ Q2)) v = (anchors G (F \ (Q1 ∪ Q2)) v).card := rfl
    omega
  have hnadj' : ¬ G.Adj u' w := by
    intro hadj
    have hle : (insert u' (insert a (Q2.erase w))).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hu'Z
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact haZ
          · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hadj.symm
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
          · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
              (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert u' (insert a (Q2.erase w))).card = (insert a (Q2.erase w)).card + 1 :=
      card_insert_of_notMem (fun h' => (mem_insert.mp h').elim hu'a
        (fun h'' => hu'Q2 (mem_erase.mp h'').2))
    have c2 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c3 := card_erase_of_mem hw
    have c4 := hQ2.2
    have c5 := dZ w hw7 hB
    omega
  have hu'w : u' ≠ w := fun e => hu'Q2 (by rw [e]; exact hw)
  rcases gap_pairR ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu'Q1 hw hu'w hnadj'
    with hK | ⟨hA', -, hdA'B, hclA'B⟩
  · exact hK
  exfalso
  have hmem : ∀ (v p : V), p ∈ anchors G (F \ (Q1 ∪ Q2)) v →
      p ∈ F ∧ p ∉ Q1 ∪ Q2 ∧ G.Adj v p := fun v p hp =>
    ⟨(mem_sdiff.mp (mem_anchors.mp hp).1).1, (mem_sdiff.mp (mem_anchors.mp hp).1).2,
      (mem_anchors.mp hp).2⟩
  by_cases hsub : anchors G (F \ (Q1 ∪ Q2)) u' ⊆ anchors G (F \ (Q1 ∪ Q2)) u
  · have hEq : anchors G (F \ (Q1 ∪ Q2)) u' = anchors G (F \ (Q1 ∪ Q2)) u := eq_of_subset_of_card_le hsub (by omega)
    exact block_false hΔ hT (O := anchors G (F \ (Q1 ∪ Q2)) u) (B := anchors G (F \ (Q1 ∪ Q2)) w) (s := u) (t := u')
      (fun p hp => (hmem u p hp).1) (fun p hp => (hmem w p hp).1) huF (hQ1F hu'Q1)
      (Ne.symm hu'u) hA hB hdAB (fun h' => (hmem u u h').2.1 huZ)
      (fun h' => (hmem w u h').2.1 huZ) (fun h' => (hmem u u' h').2.1 hu'Z)
      (fun h' => (hmem w u' h').2.1 hu'Z)
      (fun p hp q hq hpq => hclAB p (mem_union_left _ hp) q (mem_union_left _ hq) hpq)
      (fun p hp q hq => hclAB p (mem_union_left _ hp) q (mem_union_right _ hq)
        (fun e => Finset.disjoint_left.mp hdAB hp (by rw [e]; exact hq)))
      (fun p hp => (hmem u p hp).2.2.symm)
      (fun p hp => (hmem u' p (by rw [hEq]; exact hp)).2.2.symm)
      (exists_removable_outside hF huF (hrm u huZ) (dZ u hu7 hA)
        (fun p hp q hq hpq => hclAB p (mem_union_left _ hp) q (mem_union_left _ hq) hpq))
  · obtain ⟨x0, hx0, hx0n⟩ := not_subset.mp hsub
    have hx0w : x0 ∉ anchors G (F \ (Q1 ∪ Q2)) w := fun h' => Finset.disjoint_left.mp hdA'B hx0 h'
    exact block_false hΔ hT (O := anchors G (F \ (Q1 ∪ Q2)) w) (B := anchors G (F \ (Q1 ∪ Q2)) u) (s := w) (t := x0)
      (fun p hp => (hmem w p hp).1) (fun p hp => (hmem u p hp).1) hwF (hmem u' x0 hx0).1
      (fun e => (hmem u' x0 hx0).2.1 (by rw [← e]; exact hwZ)) hB hA hdAB.symm
      (fun h' => (hmem w w h').2.1 hwZ) (fun h' => (hmem u w h').2.1 hwZ) hx0w hx0n
      (fun p hp q hq hpq => hclAB p (mem_union_right _ hp) q (mem_union_right _ hq) hpq)
      (fun p hp q hq => hclAB p (mem_union_right _ hp) q (mem_union_left _ hq)
        (fun e => Finset.disjoint_left.mp hdAB hq (by rw [← e]; exact hp)))
      (fun p hp => (hmem w p hp).2.2.symm)
      (fun p hp => hclA'B p (mem_union_right _ hp) x0 (mem_union_left _ hx0)
        (fun e => hx0w (by rw [← e]; exact hp)))
      (exists_removable_outside hF hwF (hrm w hwZ) (dZ w hw7 hB)
        (fun p hp q hq hpq => hclAB p (mem_union_right _ hp) q (mem_union_right _ hq) hpq))

/-- Rabern's theorem at seven colours for removable vertices, by induction on the size. -/
theorem rabern_removable_aux : ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V), F.card ≤ n → ¬ ColOn G F 6 → (∃ v ∈ F, ColOn G (F.erase v) 6) →
    (∀ u ∈ F, degIn G F u ≤ 7) →
    (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) →
    ∃ Q ⊆ F, G.IsNClique 7 Q := by
  intro n
  induction n with
  | zero =>
    intro G inst F hn hF _ _ _
    exact (hF (colOn_of_card_le (by omega))).elim
  | succ n ih =>
    intro G inst F hn hF hrem hΔ hT
    obtain ⟨y, Q1, Q2, hy1, hy2, hQ1F, hQ2F, hint, hQ1, hQ2, -, hrm, hjoin⟩ :=
      exists_low_joinedR hF hrem hΔ hT
    by_cases hall : ∀ u ∈ Q1, ∀ w ∈ Q2, u ≠ w → G.Adj u w
    · have hZc : G.IsClique ((Q1 ∪ Q2 : Finset V) : Set V) := by
        intro p hp q hq hpq
        rcases mem_union.mp (mem_coe.mp hp) with hp1 | hp2
        · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
          · exact hQ1.1 (mem_coe.mpr hp1) (mem_coe.mpr hq1) hpq
          · exact hall p hp1 q hq2 hpq
        · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
          · exact (hall q hq1 p hp2 (Ne.symm hpq)).symm
          · exact hQ2.1 (mem_coe.mpr hp2) (mem_coe.mpr hq2) hpq
      have hcard : (Q1 ∪ Q2).card = 7 := by
        have e1 := card_union_add_card_inter Q1 Q2
        rw [hint, card_singleton, hQ1.2, hQ2.2] at e1
        omega
      exact ⟨Q1 ∪ Q2, union_subset hQ1F hQ2F, hZc, hcard⟩
    · push Not at hall
      obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hall
      exact gap_falseR (by
        intro G' inst' F' hlt
        exact ih G' F' (by omega)) hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu hw huw
        hnadj

/-- **Rabern's theorem at seven colours, for removable vertices.**  Let `F` be not 6-colourable,
with a vertex whose removal leaves it 6-colourable, and every vertex with at most seven neighbours
in `F`.  If no three pairwise adjacent vertices have seven neighbours in `F` each and can each be
removed leaving `F` 6-colourable, then `F` contains a `K₇`. -/
theorem rabernSeven_removable (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
    (hF : ¬ ColOn G F 6) (hrem : ∃ v ∈ F, ColOn G (F.erase v) 6)
    (hΔ : ∀ u ∈ F, degIn G F u ≤ 7)
    (hT : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, G.Adj x y → G.Adj y z → G.Adj x z →
      ColOn G (F.erase x) 6 → ColOn G (F.erase y) 6 → ColOn G (F.erase z) 6 →
      degIn G F x = 7 → degIn G F y = 7 → degIn G F z = 7 → False) :
    ∃ Q ⊆ F, G.IsNClique 7 Q :=
  rabern_removable_aux F.card G F le_rfl hF hrem hΔ hT

/-- **The obstruction to `K₇` is a triangle of movable vertices.**  In a graph with no `K₇`, at
every optimal `(6, 2)` state there are three pairwise adjacent vertices of `A + h` with exactly
seven neighbours in `A + h`, each of which can be removed leaving `A + h` 6-colourable (so each is
the hole of an optimal state, by `Opt.six_two_of_high`). -/
theorem Opt.six_two_movable_triangle (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (hK : G.CliqueFree 7) (ho : Opt G 6 2 U h A R) :
    ∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      ColOn G ((insert h A).erase x) 6 ∧ ColOn G ((insert h A).erase y) 6 ∧
      ColOn G ((insert h A).erase z) 6 ∧ degIn G (insert h A) x = 7 ∧
      degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7 := by
  by_contra hex
  have hF : ¬ ColOn G (insert h A) 6 := ho.1.not_colOn_left hU rfl
  have hrem : ∃ v ∈ insert h A, ColOn G ((insert h A).erase v) 6 :=
    ⟨h, mem_insert_self h A, by rw [erase_insert ho.1.notMem_left]; exact ho.1.2.2.2.1⟩
  obtain ⟨Q, -, hQ⟩ := rabernSeven_removable G (insert h A) hF hrem
    (fun u hu => ho.six_two_degIn_J_le hU hΔ hu)
    (fun x hx y hy z hz a1 a2 a3 c1 c2 c3 e1 e2' e3 =>
      hex ⟨x, hx, y, hy, z, hz, a1, a2, a3, c1, c2, c3, e1, e2', e3⟩)
  exact hK Q hQ

/-- **`K₇`, or a triangle of movable vertices.**  If every degree is at most nine and `G` is not
8-colourable, then `G` contains a `K₇`, or some 8-critical set has at every optimal `(6, 2)` state
three pairwise adjacent vertices with exactly seven neighbours in `A + h`, each of which can be
made the hole. -/
theorem k7_or_movable_triangle (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 7 Q) ∨
      ∃ U : Finset V, Crit G 8 U ∧ ∀ (h : V) (A R : Finset V), Opt G 6 2 U h A R →
        ∃ x ∈ insert h A, ∃ y ∈ insert h A, ∃ z ∈ insert h A, G.Adj x y ∧ G.Adj y z ∧
          G.Adj x z ∧ ColOn G ((insert h A).erase x) 6 ∧ ColOn G ((insert h A).erase y) 6 ∧
          ColOn G ((insert h A).erase z) 6 ∧ degIn G (insert h A) x = 7 ∧
          degIn G (insert h A) y = 7 ∧ degIn G (insert h A) z = 7 := by
  rcases Classical.em (∃ Q : Finset V, G.IsNClique 7 Q) with hQ | hQ
  · exact Or.inl hQ
  · right
    have hK : G.CliqueFree 7 := fun Q hQ' => hQ ⟨Q, hQ'⟩
    rw [← colOn_univ_iff] at hno
    obtain ⟨U, -, hU⟩ := exists_crit univ hno
    exact ⟨U, hU, fun h A R ho => ho.six_two_movable_triangle hU hΔ hK⟩

/-! ### Rabern's theorem for every odd number of colours, for removable vertices

The proof above with `3` replaced by a parameter `tt ≥ 3` (the text of this section, inside the
namespace `Gen`, is produced from the checked text by a script and then checked itself).  The
condition on three pairwise adjacent vertices becomes: no `tt` pairwise adjacent removable vertices
of degree `2 tt + 1`. -/

section General

variable {tt : ℕ} [Fact (3 ≤ tt)]

namespace Gen

theorem opt_tt_le (hU : ¬ ColOn G U (tt + tt)) (ho : Opt G tt tt U h A R) :
    tt + tt ≤ degIn G U h := by
  have h1 := ho.1.le_left' hU rfl
  have h2 := ho.1.le_right' hU rfl
  have h3 := ho.1.degIn_hole
  omega

/-- A (tt + 1)-clique whose vertices have three neighbours in `J` has no further neighbour in `J`. -/
theorem closed_of_k4 {J Q : Finset V} (hQJ : Q ⊆ J) (hQ : G.IsNClique (tt + 1) Q)
    (hdeg : ∀ v ∈ Q, degIn G J v = tt) {u w : V} (hu : u ∈ Q) (hw : w ∈ J) (huw : G.Adj u w) :
    w ∈ Q := by
  have ht3 : 3 ≤ tt := Fact.out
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

/-- A colouring of the merged graph gives a colouring of `G`. -/
theorem colOn_of_merge {F : Finset V} {u w : V} (hu : u ∈ F) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hc : ColOn (merge G u w) (F.erase w) (tt + tt)) : ColOn G F (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨c, hlt, hne⟩ := hc
  have huF : u ∈ F.erase w := mem_erase.mpr ⟨huw, hu⟩
  refine ⟨fun v => if v = w then c u else c v, ?_, ?_⟩
  · intro v hv
    show (if v = w then c u else c v) < (tt + tt)
    by_cases hvw : v = w
    · rw [if_pos hvw]; exact hlt u huF
    · rw [if_neg hvw]; exact hlt v (mem_erase.mpr ⟨hvw, hv⟩)
  · intro p hp q hq hpq
    show (if p = w then c u else c p) ≠ (if q = w then c u else c q)
    by_cases hpw : p = w
    · rw [hpw] at hpq
      have hqw : q ≠ w := (G.ne_of_adj hpq).symm
      have huq : u ≠ q := fun e => hnadj (by rw [e]; exact hpq.symm)
      rw [if_pos hpw, if_neg hqw]
      exact hne u huF q (mem_erase.mpr ⟨hqw, hq⟩)
        (merge_adj.mpr ⟨huq, Or.inr (Or.inl ⟨rfl, hpq⟩)⟩)
    · by_cases hqw : q = w
      · rw [hqw] at hpq
        have hup : u ≠ p := fun e => hnadj (by rw [e]; exact hpq)
        rw [if_neg hpw, if_pos hqw]
        exact (hne u huF p (mem_erase.mpr ⟨hpw, hp⟩)
          (merge_adj.mpr ⟨hup, Or.inr (Or.inl ⟨rfl, hpq.symm⟩)⟩)).symm
      · rw [if_neg hpw, if_neg hqw]
        exact hne p (mem_erase.mpr ⟨hpw, hp⟩) q (mem_erase.mpr ⟨hqw, hq⟩)
          (merge_adj.mpr ⟨G.ne_of_adj hpq, Or.inl hpq⟩)

/-- Seven distinct neighbours. -/
theorem seven_le_degIn {S A B : Finset V} {v s t : V} (hA : A ⊆ S) (hB : B ⊆ S) (hs : s ∈ S)
    (ht : t ∈ S) (hAB : Disjoint A B) (hAc : A.card = (tt - 1)) (hBc : B.card = tt) (htA : t ∉ A)
    (htB : t ∉ B) (hsA : s ∉ A) (hsB : s ∉ B) (hst : s ≠ t) (hadjA : ∀ x ∈ A, G.Adj v x)
    (hadjB : ∀ x ∈ B, G.Adj v x) (hvs : G.Adj v s) (hvt : G.Adj v t) : (tt + tt + 1) ≤ degIn G S v := by
  have ht3 : 3 ≤ tt := Fact.out
  have hsub : insert s (insert t (A ∪ B)) ⊆ anchors G S v := by
    intro x hx
    rcases mem_insert.mp hx with e | hx
    · rw [e]; exact mem_anchors.mpr ⟨hs, hvs⟩
    · rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_anchors.mpr ⟨ht, hvt⟩
      · rcases mem_union.mp hx with hx | hx
        · exact mem_anchors.mpr ⟨hA hx, hadjA x hx⟩
        · exact mem_anchors.mpr ⟨hB hx, hadjB x hx⟩
  have h1 : t ∉ A ∪ B := fun h' => (mem_union.mp h').elim htA htB
  have h2 : s ∉ insert t (A ∪ B) := fun h' => (mem_insert.mp h').elim hst
    (fun h'' => (mem_union.mp h'').elim hsA hsB)
  have hc := card_le_card hsub
  have c1 : (insert s (insert t (A ∪ B))).card = (insert t (A ∪ B)).card + 1 :=
    card_insert_of_notMem h2
  have c2 : (insert t (A ∪ B)).card = (A ∪ B).card + 1 := card_insert_of_notMem h1
  have c3 : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hAB
  have c4 : degIn G S v = (anchors G S v).card := rfl
  omega

/-- **A tight side with three colours.**  If the hole has exactly three neighbours in `A`, it lies
in a (tt + 1)-clique inside `A + h` whose vertices have no further neighbour in `A + h`, and every vertex
of that clique is the hole of an optimal state with the same `R`. -/
theorem tight_k4R {n : ℕ} (hU : ¬ ColOn G U n) (har : tt + r = n) (ho : Opt G tt r U h A R)
    (h3 : degIn G A h = tt) :
    ∃ Q ⊆ insert h A, h ∈ Q ∧ G.IsNClique (tt + 1) Q ∧ (∀ v ∈ Q, degIn G (insert h A) v = tt) ∧
      ∀ v ∈ Q, Opt G tt r U v ((insert h A).erase v) R := by
  have ht3 : 3 ≤ tt := Fact.out
  have hA : ColOn G A tt := ho.1.2.2.2.1
  obtain ⟨Q, hQJ, hhQ, hQ, hdeg⟩ := tight_clique (k := tt) ht3 (mem_insert_self h A)
    (ho.1.not_colOn_left' hU har)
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
  have hc : ColOn G ((insert h A).erase v) tt := by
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
    have h1 : ColOn G (Q.erase v) tt := by
      refine colOn_of_card_le ?_
      have hq := hQ.2
      have he := card_erase_of_mem hv
      omega
    have h2 : ColOn G (insert h A \ Q) tt := by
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

/-- From a state for the split `tt + tt` whose hole is tight on the first side: a state whose hole
has degree six and lies in a (tt + 1)-clique on each side. -/
theorem low_double_k4_of_tightR {F : Finset V} (hF : ¬ ColOn G F (tt + tt))
    (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {x : V} {X1 X2 : Finset V} (ho : Opt G tt tt F x X1 X2) (h3 : degIn G X1 x = tt) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G tt tt F y Y1 Y2 ∧ degIn G F y = (tt + tt) ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique (tt + 1) Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = tt) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique (tt + 1) Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨Q, hQJ, hxQ, hQ, hdeg, hopt⟩ := tight_k4R hF rfl ho h3
  have hQF : Q ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left X2 (hQJ hw)
  obtain ⟨v, hvQ, hv6⟩ : ∃ v ∈ Q, degIn G F v = (tt + tt) := by
    by_contra hno
    push Not at hno
    have h7 : ∀ v ∈ Q, degIn G F v = (tt + tt + 1) := by
      intro v hv
      have a1 := hΔ v (hQF hv)
      have a2 := opt_tt_le hF (hopt v hv)
      have a3 := hno v hv
      omega
    have hcl : G.IsNClique (Q.erase x).card (Q.erase x) :=
      ⟨fun p hp q hq hpq => hQ.1 (mem_coe.mpr (mem_erase.mp (mem_coe.mp hp)).2)
        (mem_coe.mpr (mem_erase.mp (mem_coe.mp hq)).2) hpq, rfl⟩
    have hc' : (Q.erase x).card = tt := by
      have e1 := card_erase_of_mem hxQ
      have ec := hQ.2
      omega
    rw [hc'] at hcl
    exact hT (Q.erase x) (fun v hv => hQF (mem_erase.mp hv).2) hcl
      (fun v hv => (hopt v (mem_erase.mp hv).2).1.colOn_erase)
      (fun v hv => h7 v (mem_erase.mp hv).2)
  have hov := hopt v hvQ
  have hdv : degIn G ((insert x X1).erase v) v = tt := by
    rw [degIn_erase_self]
    exact hdeg v hvQ
  have hsum := hov.1.degIn_hole
  have h3' : degIn G X2 v = tt := by
    have a1 := hov.1.le_right' hF rfl
    omega
  obtain ⟨Q2, hQ2J, hvQ2, hQ2, hdeg2, -⟩ := tight_k4R hF rfl hov.symm h3'
  refine ⟨v, (insert x X1).erase v, X2, hov, hv6, ⟨Q, ?_, hvQ, hQ, ?_⟩,
    ⟨Q2, hQ2J, hvQ2, hQ2, hdeg2⟩⟩
  · rw [insert_erase (hQJ hvQ)]
    exact hQJ
  · rw [insert_erase (hQJ hvQ)]
    exact hdeg

/-- **The first half of Rabern's theorem at seven colours.**  Let `F` be (tt + tt + 1)-critical with all degrees
at most seven and no three pairwise adjacent vertices of degree seven.  Then some optimal state for
the split `tt + tt` of `F` has a hole of degree six that lies in a (tt + 1)-clique inside each side, and
the vertices of each clique have no further neighbour on their side. -/
theorem exists_low_double_k4R {F : Finset V} (hF : ¬ ColOn G F (tt + tt))
    (hrem : ∃ v ∈ F, ColOn G (F.erase v) (tt + tt))
    (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False) :
    ∃ (y : V) (Y1 Y2 : Finset V), Opt G tt tt F y Y1 Y2 ∧ degIn G F y = (tt + tt) ∧
      (∃ Q1 ⊆ insert y Y1, y ∈ Q1 ∧ G.IsNClique (tt + 1) Q1 ∧ ∀ v ∈ Q1, degIn G (insert y Y1) v = tt) ∧
      (∃ Q2 ⊆ insert y Y2, y ∈ Q2 ∧ G.IsNClique (tt + 1) Q2 ∧ ∀ v ∈ Q2, degIn G (insert y Y2) v = tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨x, X1, X2, ho⟩ := exists_opt' (a := tt) (r := tt) hrem rfl
  have h1 := ho.1.le_left' hF rfl
  have h2 := ho.1.le_right' hF rfl
  have hsum := ho.1.degIn_hole
  have h7 := hΔ x ho.1.1
  rcases Nat.lt_or_ge tt (degIn G X1 x) with hgt | hle
  · have h3 : degIn G X2 x = tt := by omega
    obtain ⟨y, Y1, Y2, hoy, h6, c1, c2⟩ := low_double_k4_of_tightR hF hΔ hT ho.symm h3
    exact ⟨y, Y2, Y1, hoy.symm, h6, c2, c1⟩
  · have h3 : degIn G X1 x = tt := by omega
    exact low_double_k4_of_tightR hF hΔ hT ho h3

/-- A (tt + 1)-clique of `F` has a vertex of degree six other than any given one of its vertices. -/
theorem exists_low_of_k4R {F : Finset V} (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {Q : Finset V} (hQF : Q ⊆ F) (hQ : G.IsNClique (tt + 1) Q) (hge : ∀ v ∈ Q, (tt + tt) ≤ degIn G F v)
    (hrm : ∀ v ∈ Q, ColOn G (F.erase v) (tt + tt)) {g : V} (hg : g ∈ Q) :
    ∃ v ∈ Q, v ≠ g ∧ degIn G F v = (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  by_contra hno
  have h7 : ∀ v ∈ Q.erase g, degIn G F v = (tt + tt + 1) := by
    intro v hv
    obtain ⟨hvg, hvQ⟩ := mem_erase.mp hv
    have a1 := hΔ v (hQF hvQ)
    have a2 := hge v hvQ
    have a3 : degIn G F v ≠ (tt + tt) := fun h6 => hno ⟨v, hvQ, hvg, h6⟩
    omega
  have hcl : G.IsNClique (Q.erase g).card (Q.erase g) :=
    ⟨fun p hp q hq hpq => hQ.1 (mem_coe.mpr (mem_erase.mp (mem_coe.mp hp)).2)
      (mem_coe.mpr (mem_erase.mp (mem_coe.mp hq)).2) hpq, rfl⟩
  have hc' : (Q.erase g).card = tt := by
    have e1 := card_erase_of_mem hg
    have ec := hQ.2
    omega
  rw [hc'] at hcl
  exact hT (Q.erase g) (fun v hv => hQF (mem_erase.mp hv).2) hcl
    (fun v hv => hrm v (mem_erase.mp hv).2) h7

/-- What a walk of low holes has left behind.  The current state is `(g; X, W)`: the walk came from
`W` and goes on into `X`.  `S` holds the vertices visited so far (the hole excepted), `P` the earlier
holes, `T2` the triangle of the first hole `y` on the side the walk did not enter. -/
structure TrailR (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) (y : V) (T2 : Finset V)
    (g : V) (X W S P : Finset V) : Prop where
  opt : Opt G tt tt F g X W
  low : degIn G F g = (tt + tt)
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
theorem trail_stepR {F : Finset V} (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = (tt + tt))
    (hstat : ∀ c ∈ T2, degIn G F c = (tt + tt) → ∀ z ∈ T1, ¬ G.Adj c z)
    {g : V} {X W S P : Finset V} (tr : TrailR (tt := tt) G F y T2 g X W S P) :
    ∃ (g' : V) (X' W' S' P' : Finset V), TrailR (tt := tt) G F y T2 g' X' W' S' P' ∧ S.card < S'.card := by
  have ht3 : 3 ≤ tt := Fact.out
  have ho := tr.opt
  have hdisj : ∀ x, x ∈ X → x ∈ W → False := fun x hx hw =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx hw
  have hgX : g ∉ X := ho.1.notMem_left
  have hgW : g ∉ W := ho.1.notMem_right
  have h1 := ho.1.le_left' hF rfl
  have h2 := ho.1.le_right' hF rfl
  have hsum := ho.1.degIn_hole
  have hlow := tr.low
  have h3 : degIn G X g = tt := by omega
  obtain ⟨Q, hQJ, hgQ, hQ, hdeg, hopt⟩ := tight_k4R hF rfl ho h3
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
        have hdc : degIn G ((insert g X).erase c) c = tt := by
          rw [degIn_erase_self]; exact hdeg c hcQ
        have hsumc := hoc.1.degIn_hole
        have hWc : degIn G W c = tt := by omega
        obtain ⟨Q', hQ'J, hcQ', hQ', hdeg', -⟩ := tight_k4R hF rfl hoc.symm hWc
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
  obtain ⟨g', hg'Q, hg'g, hg'6⟩ := exists_low_of_k4R hF hΔ hT hQF hQ (fun v hv => opt_tt_le hF (hopt v hv))
    (fun v hv => (hopt v hv).1.colOn_erase) hgQ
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
theorem trail_falseR {F : Finset V} (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {T1 T2 : Finset V}
    (hyN : ∀ x ∈ F, G.Adj y x → x ∈ T1 ∨ x ∈ T2)
    (hT2y : ∀ c ∈ T2, G.Adj y c)
    (hT2c : ∀ c ∈ T2, ∀ d ∈ T2, c ≠ d → G.Adj c d)
    (hT2low : ∃ c ∈ T2, degIn G F c = (tt + tt))
    (hstat : ∀ c ∈ T2, degIn G F c = (tt + tt) → ∀ z ∈ T1, ¬ G.Adj c z) :
    ∀ (n : ℕ) (g : V) (X W S P : Finset V), TrailR (tt := tt) G F y T2 g X W S P →
      F.card ≤ S.card + n → False := by
  have ht3 : 3 ≤ tt := Fact.out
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
    obtain ⟨g', X', W', S', P', tr', hlt⟩ := trail_stepR hF hΔ hT hyN hT2y hT2c hT2low hstat tr
    exact ih g' X' W' S' P' tr' (by omega)

/-- A low neighbour of a low hole has a neighbour among the hole's neighbours on the other side. -/
theorem low_has_nbrR {F : Finset V} (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {Y1 Y2 : Finset V} (ho : Opt G tt tt F y Y1 Y2) (hy : degIn G F y = (tt + tt))
    {b : V} (hb : b ∈ Y1) (hyb : G.Adj y b) (hb6 : degIn G F b = (tt + tt)) :
    ∃ t ∈ Y2, G.Adj y t ∧ G.Adj b t := by
  have ht3 : 3 ≤ tt := Fact.out
  by_contra hbad
  have hbad' : ∀ t ∈ Y2, G.Adj y t → ¬ G.Adj b t := fun t ht hyt hbt => hbad ⟨t, ht, hyt, hbt⟩
  have hdisj : ∀ x, x ∈ Y1 → x ∈ Y2 → False := fun x hx1 hx2 =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx1 hx2
  have hy1 : y ∉ Y1 := ho.1.notMem_left
  have hy2 : y ∉ Y2 := ho.1.notMem_right
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = tt := by omega
  have h32 : degIn G Y2 y = tt := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, hopt2⟩ := tight_k4R hF rfl ho.symm h32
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
  have hT2low : ∃ c ∈ Q2.erase y, degIn G F c = (tt + tt) := by
    obtain ⟨c, hcQ, hcy, hc6⟩ := exists_low_of_k4R hF hΔ hT hQ2F hQ2 (fun v hv => opt_tt_le hF (hopt2 v hv))
      (fun v hv => (hopt2 v hv).1.colOn_erase) hyQ2
    exact ⟨c, mem_erase.mpr ⟨hcy, hcQ⟩, hc6⟩
  have hstat : ∀ c ∈ Q2.erase y, degIn G F c = (tt + tt) → ∀ z ∈ Q1.erase y, ¬ G.Adj c z := by
    intro c hc hc6 z hz hcz
    obtain ⟨hcy, hcQ2⟩ := mem_erase.mp hc
    obtain ⟨hzy, hzQ1⟩ := mem_erase.mp hz
    have hcY2 := hT2Y2 c hc
    have hzY1 := hT1Y1 z hz
    have hoc := hopt2 c hcQ2
    have hdc : degIn G ((insert y Y2).erase c) c = tt := by
      rw [degIn_erase_self]; exact hdeg2 c hcQ2
    have hsumc := hoc.1.degIn_hole
    have h3c : degIn G Y1 c = tt := by omega
    obtain ⟨Qc, hQcJ, hcQc, hQc, hdegc, -⟩ := tight_k4R hF rfl hoc.symm h3c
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
  have tr : TrailR (tt := tt) G F y (Q2.erase y) b Y2 ((insert y Y1).erase b)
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
  exact trail_falseR hF hΔ hT hyN hT2y hT2c hT2low hstat F.card b _ _ _ _ tr (Nat.le_add_left _ _)

/-- A low neighbour of a low hole is adjacent to every neighbour of the hole on the other side. -/
theorem low_joinedR {F : Finset V} (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {Y1 Y2 : Finset V} (ho : Opt G tt tt F y Y1 Y2) (hy : degIn G F y = (tt + tt))
    {b : V} (hb : b ∈ Y1) (hyb : G.Adj y b) (hb6 : degIn G F b = (tt + tt)) :
    ∀ t ∈ Y2, G.Adj y t → G.Adj b t := by
  have ht3 : 3 ≤ tt := Fact.out
  intro t ht hyt
  obtain ⟨t0, ht0, hyt0, hbt0⟩ := low_has_nbrR hF hΔ hT ho hy hb hyb hb6
  by_cases htt : t0 = t
  · rw [← htt]; exact hbt0
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = tt := by omega
  have h32 : degIn G Y2 y = tt := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, hdeg1, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, hdeg2, -⟩ := tight_k4R hF rfl ho.symm h32
  have hbQ1 : b ∈ Q1 := closed_of_k4 hQ1J hQ1 hdeg1 hyQ1 (mem_insert_of_mem hb) hyb
  have hob := hopt1 b hbQ1
  have hdb : degIn G ((insert y Y1).erase b) b = tt := by
    rw [degIn_erase_self]; exact hdeg1 b hbQ1
  have hsumb := hob.1.degIn_hole
  have h3b : degIn G Y2 b = tt := by omega
  obtain ⟨Qb, hQbJ, hbQb, hQb, hdegb, -⟩ := tight_k4R hF rfl hob.symm h3b
  have ht0Q2 : t0 ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht0) hyt0
  have htQ2 : t ∈ Q2 := closed_of_k4 hQ2J hQ2 hdeg2 hyQ2 (mem_insert_of_mem ht) hyt
  have ht0Qb : t0 ∈ Qb := closed_of_k4 hQbJ hQb hdegb hbQb (mem_insert_of_mem ht0) hbt0
  have htQb : t ∈ Qb := closed_of_k4 hQbJ hQb hdegb ht0Qb (mem_insert_of_mem ht)
    (hQ2.1 (mem_coe.mpr ht0Q2) (mem_coe.mpr htQ2) htt)
  have hbt : b ≠ t := fun e => Finset.disjoint_left.mp ho.1.2.2.1 hb (by rw [e]; exact ht)
  exact hQb.1 (mem_coe.mpr hbQb) (mem_coe.mpr htQb) hbt

/-- **The main lemma for a set that is only not (tt + tt)-colourable.**  Let `F` be not (tt + tt)-colourable, with a
vertex whose removal leaves it (tt + tt)-colourable, all degrees at most seven, and no three pairwise
adjacent vertices of degree seven each of whose removal leaves `F` (tt + tt)-colourable.  Then there are a
vertex `y` of degree six and two (tt + 1)-cliques meeting in `y` alone, all of whose vertices can be
removed, such that every vertex of degree six in them is adjacent to every other vertex of them. -/
theorem exists_low_joinedR {F : Finset V} (hF : ¬ ColOn G F (tt + tt))
    (hrem : ∃ v ∈ F, ColOn G (F.erase v) (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False) :
    ∃ (y : V) (Q1 Q2 : Finset V), y ∈ Q1 ∧ y ∈ Q2 ∧ Q1 ⊆ F ∧ Q2 ⊆ F ∧ Q1 ∩ Q2 = {y} ∧
      G.IsNClique (tt + 1) Q1 ∧ G.IsNClique (tt + 1) Q2 ∧ degIn G F y = (tt + tt) ∧
      (∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) (tt + tt)) ∧
      ∀ b ∈ Q1 ∪ Q2, degIn G F b = (tt + tt) → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨y, Y1, Y2, ho, hy6, -, -⟩ := exists_low_double_k4R hF hrem hΔ hT
  have d1 := ho.1.le_left' hF rfl
  have d2 := ho.1.le_right' hF rfl
  have dsum := ho.1.degIn_hole
  have h31 : degIn G Y1 y = tt := by omega
  have h32 : degIn G Y2 y = tt := by omega
  obtain ⟨Q1, hQ1J, hyQ1, hQ1, -, hopt1⟩ := tight_k4R hF rfl ho h31
  obtain ⟨Q2, hQ2J, hyQ2, hQ2, -, hopt2⟩ := tight_k4R hF rfl ho.symm h32
  have hdisj : ∀ x, x ∈ Y1 → x ∈ Y2 → False := fun x hx1 hx2 =>
    Finset.disjoint_left.mp ho.1.2.2.1 hx1 hx2
  have hJ1F : insert y Y1 ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_left Y2 hw
  have hY2F : Y2 ⊆ F := fun w hw => ho.1.left_union ▸ mem_union_right (insert y Y1) hw
  have hQ2F : Q2 ⊆ F := fun w hw => by
    rcases mem_insert.mp (hQ2J hw) with e | hw2
    · rw [e]; exact ho.1.1
    · exact hY2F hw2
  have key1 : ∀ b ∈ Q1, degIn G F b = (tt + tt) → ∀ t ∈ Q2, b ≠ t → G.Adj b t := by
    intro b hb hb6 t ht hbt
    by_cases hby : b = y
    · rw [hby] at hbt ⊢
      exact hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr ht) hbt
    by_cases hty : t = y
    · rw [hty]
      exact hQ1.1 (mem_coe.mpr hb) (mem_coe.mpr hyQ1) hby
    exact low_joinedR hF hΔ hT ho hy6 ((mem_insert.mp (hQ1J hb)).resolve_left hby)
      (hQ1.1 (mem_coe.mpr hyQ1) (mem_coe.mpr hb) (Ne.symm hby)) hb6 t
      ((mem_insert.mp (hQ2J ht)).resolve_left hty)
      (hQ2.1 (mem_coe.mpr hyQ2) (mem_coe.mpr ht) (Ne.symm hty))
  have key2 : ∀ c ∈ Q2, degIn G F c = (tt + tt) → ∀ t ∈ Q1, c ≠ t → G.Adj c t := by
    intro c hc hc6 t ht hct
    by_cases hcy : c = y
    · rw [hcy] at hct ⊢
      exact hQ1.1 (mem_coe.mpr hyQ1) (mem_coe.mpr ht) hct
    by_cases hty : t = y
    · rw [hty]
      exact hQ2.1 (mem_coe.mpr hc) (mem_coe.mpr hyQ2) hcy
    exact low_joinedR hF hΔ hT ho.symm hy6 ((mem_insert.mp (hQ2J hc)).resolve_left hcy)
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
  · intro v hv
    rcases mem_union.mp hv with hv1 | hv2
    · exact (hopt1 v hv1).1.colOn_erase
    · exact (hopt2 v hv2).1.colOn_erase
  · intro b hb hb6 t ht hbt
    rcases mem_union.mp hb with hb1 | hb2
    · rcases mem_union.mp ht with ht1 | ht2
      · exact hQ1.1 (mem_coe.mpr hb1) (mem_coe.mpr ht1) hbt
      · exact key1 b hb1 hb6 t ht2 hbt
    · rcases mem_union.mp ht with ht1 | ht2
      · exact key2 b hb2 hb6 t ht1 hbt
      · exact hQ2.1 (mem_coe.mpr hb2) (mem_coe.mpr ht2) hbt

/-- Recolouring: if `v` can be removed and the colour of its neighbour `o` is used by no other
neighbour of `v`, then `o` can be removed. -/
theorem colOn_erase_of_unique {J : Finset V} {v o : V} (hv : v ∈ J) (ho : o ∈ J) (hvo : v ≠ o)
    {c : V → ℕ} (hlt : ∀ x ∈ J.erase v, c x < (tt + tt))
    (hne : ∀ p ∈ J.erase v, ∀ q ∈ J.erase v, G.Adj p q → c p ≠ c q)
    (huniq : ∀ x ∈ J, x ≠ o → G.Adj v x → c x ≠ c o) : ColOn G (J.erase o) (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  refine ⟨fun z => if z = v then c o else c z, ?_, ?_⟩
  · intro z hz
    show (if z = v then c o else c z) < (tt + tt)
    by_cases hzv : z = v
    · rw [if_pos hzv]; exact hlt o (mem_erase.mpr ⟨Ne.symm hvo, ho⟩)
    · rw [if_neg hzv]; exact hlt z (mem_erase.mpr ⟨hzv, (mem_erase.mp hz).2⟩)
  · intro p hp q hq hpq
    show (if p = v then c o else c p) ≠ (if q = v then c o else c q)
    obtain ⟨hpo, hpJ⟩ := mem_erase.mp hp
    obtain ⟨hqo, hqJ⟩ := mem_erase.mp hq
    by_cases hpv : p = v
    · have hqv : q ≠ v := fun e => G.ne_of_adj hpq (by rw [hpv, e])
      rw [if_pos hpv, if_neg hqv]
      rw [hpv] at hpq
      exact (huniq q hqJ hqo hpq).symm
    · by_cases hqv : q = v
      · rw [if_neg hpv, if_pos hqv]
        rw [hqv] at hpq
        exact huniq p hpJ hpo hpq.symm
      · rw [if_neg hpv, if_neg hqv]
        exact hne p (mem_erase.mpr ⟨hpv, hpJ⟩) q (mem_erase.mpr ⟨hqv, hqJ⟩) hpq

theorem removable_of_twin {J : Finset V} {o1 o2 : V} (h1 : o1 ∈ J) (h2 : o2 ∈ J)
    (hadj : G.Adj o1 o2) (hrem : ColOn G (J.erase o1) (tt + tt))
    (hall : ∀ x ∈ J, x ≠ o2 → G.Adj o1 x → G.Adj x o2) : ColOn G (J.erase o2) (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨c, hlt, hne⟩ := hrem
  exact colOn_erase_of_unique h1 h2 (G.ne_of_adj hadj) hlt hne (fun x hx hxo hax =>
    hne x (mem_erase.mpr ⟨(G.ne_of_adj hax).symm, hx⟩) o2
      (mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, h2⟩) (hall x hx hxo hax))

/-- A removable vertex with at most four neighbours in `Z`, whose other neighbours are pairwise
adjacent, has a removable neighbour outside `Z`. -/
theorem exists_removable_outside {J Z : Finset V} (hJ : ¬ ColOn G J (tt + tt)) {u : V} (hu : u ∈ J)
    (hrem : ColOn G (J.erase u) (tt + tt)) (hdZ : degIn G Z u ≤ (tt + 1))
    (hcl : ∀ p ∈ anchors G (J \ Z) u, ∀ q ∈ anchors G (J \ Z) u, p ≠ q → G.Adj p q) :
    ∃ o ∈ anchors G (J \ Z) u, ColOn G (J.erase o) (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  obtain ⟨c, hlt, hne⟩ := hrem
  by_contra hno
  have hd : (anchors G Z u).card ≤ (tt + 1) := hdZ
  have hS4 : ((anchors G Z u).image c).card ≤ (tt + 1) := le_trans card_image_le hd
  have hin : ∀ x ∈ J, G.Adj u x → c x ∈ (anchors G Z u).image c := by
    intro x hx hax
    by_cases hxZ : x ∈ Z
    · exact mem_image_of_mem c (mem_anchors.mpr ⟨hxZ, hax⟩)
    · have hxO : x ∈ anchors G (J \ Z) u := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hx, hxZ⟩, hax⟩
      by_contra hnot
      refine hno ⟨x, hxO, colOn_erase_of_unique hu hx (G.ne_of_adj hax) hlt hne ?_⟩
      intro z hz hzx haz
      by_cases hzZ : z ∈ Z
      · intro e
        exact hnot (by rw [← e]; exact mem_image_of_mem c (mem_anchors.mpr ⟨hzZ, haz⟩))
      · have hzO : z ∈ anchors G (J \ Z) u := mem_anchors.mpr ⟨mem_sdiff.mpr ⟨hz, hzZ⟩, haz⟩
        exact hne z (mem_erase.mpr ⟨(G.ne_of_adj haz).symm, hz⟩) x
          (mem_erase.mpr ⟨(G.ne_of_adj hax).symm, hx⟩) (hcl z hzO x hxO hzx)
  obtain ⟨k, hk, hkS⟩ : ∃ k ∈ range (tt + tt), k ∉ (anchors G Z u).image c := by
    by_contra hcon
    have hsub : range (tt + tt) ⊆ (anchors G Z u).image c := fun k hk => by
      by_contra hk'
      exact hcon ⟨k, hk, hk'⟩
    have h6 := card_le_card hsub
    rw [card_range] at h6
    omega
  refine hJ ⟨fun z => if z = u then k else c z, ?_, ?_⟩
  · intro z hz
    show (if z = u then k else c z) < (tt + tt)
    by_cases hzu : z = u
    · rw [if_pos hzu]; exact mem_range.mp hk
    · rw [if_neg hzu]; exact hlt z (mem_erase.mpr ⟨hzu, hz⟩)
  · intro p hp q hq hpq
    show (if p = u then k else c p) ≠ (if q = u then k else c q)
    by_cases hpu : p = u
    · have hqu : q ≠ u := fun e => G.ne_of_adj hpq (by rw [hpu, e])
      rw [if_pos hpu, if_neg hqu]
      rw [hpu] at hpq
      exact fun e => hkS (by rw [e]; exact hin q hq hpq)
    · by_cases hqu : q = u
      · rw [if_neg hpu, if_pos hqu]
        rw [hqu] at hpq
        exact fun e => hkS (by rw [← e]; exact hin p hp hpq.symm)
      · rw [if_neg hpu, if_neg hqu]
        exact hne p (mem_erase.mpr ⟨hpu, hp⟩) q (mem_erase.mpr ⟨hqu, hq⟩) hpq

/-- With seven neighbours in all, the seven named ones are all of them. -/
theorem nbr_of_seven {S A B : Finset V} {v s t : V} (hA : A ⊆ S) (hB : B ⊆ S) (hs : s ∈ S)
    (ht : t ∈ S) (hAB : Disjoint A B) (hAc : A.card = (tt - 1)) (hBc : B.card = tt) (htA : t ∉ A)
    (htB : t ∉ B) (hsA : s ∉ A) (hsB : s ∉ B) (hst : s ≠ t) (hadjA : ∀ x ∈ A, G.Adj v x)
    (hadjB : ∀ x ∈ B, G.Adj v x) (hvs : G.Adj v s) (hvt : G.Adj v t) (hle : degIn G S v ≤ (tt + tt + 1)) :
    ∀ x ∈ S, G.Adj v x → x = s ∨ x = t ∨ x ∈ A ∨ x ∈ B := by
  have ht3 : 3 ≤ tt := Fact.out
  have hsub : insert s (insert t (A ∪ B)) ⊆ anchors G S v := by
    intro x hx
    rcases mem_insert.mp hx with e | hx
    · rw [e]; exact mem_anchors.mpr ⟨hs, hvs⟩
    · rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_anchors.mpr ⟨ht, hvt⟩
      · rcases mem_union.mp hx with hx | hx
        · exact mem_anchors.mpr ⟨hA hx, hadjA x hx⟩
        · exact mem_anchors.mpr ⟨hB hx, hadjB x hx⟩
  have h1 : t ∉ A ∪ B := fun h' => (mem_union.mp h').elim htA htB
  have h2 : s ∉ insert t (A ∪ B) := fun h' => (mem_insert.mp h').elim hst
    (fun h'' => (mem_union.mp h'').elim hsA hsB)
  have c1 : (insert s (insert t (A ∪ B))).card = (insert t (A ∪ B)).card + 1 :=
    card_insert_of_notMem h2
  have c2 : (insert t (A ∪ B)).card = (A ∪ B).card + 1 := card_insert_of_notMem h1
  have c3 : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hAB
  have c4 : degIn G S v = (anchors G S v).card := rfl
  have heq := eq_of_subset_of_card_le hsub (by omega)
  intro x hx hax
  have hxa : x ∈ anchors G S v := mem_anchors.mpr ⟨hx, hax⟩
  rw [← heq] at hxa
  rcases mem_insert.mp hxa with e | hxa
  · exact Or.inl e
  · rcases mem_insert.mp hxa with e | hxa
    · exact Or.inr (Or.inl e)
    · rcases mem_union.mp hxa with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- A triangle `O` each of whose vertices is adjacent to `s`, `t` and the three vertices of `B`,
with one removable vertex, is a triangle of removable vertices of degree seven. -/
theorem block_false {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {O B : Finset V} {s t : V} (hOF : O ⊆ F) (hBF : B ⊆ F) (hs : s ∈ F) (ht : t ∈ F)
    (hst : s ≠ t) (hO3 : O.card = tt) (hB3 : B.card = tt) (hOB : Disjoint O B) (hsO : s ∉ O)
    (hsB : s ∉ B) (htO : t ∉ O) (htB : t ∉ B) (hOO : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → G.Adj p q)
    (hOBadj : ∀ p ∈ O, ∀ q ∈ B, G.Adj p q) (hOs : ∀ p ∈ O, G.Adj p s)
    (hOt : ∀ p ∈ O, G.Adj p t) (hone : ∃ o ∈ O, ColOn G (F.erase o) (tt + tt)) : False := by
  have ht3 : 3 ≤ tt := Fact.out
  have hdis : ∀ p, Disjoint (O.erase p) B := fun p =>
    Finset.disjoint_left.mpr fun x hx hx' => Finset.disjoint_left.mp hOB (mem_erase.mp hx).2 hx'
  have hc2 : ∀ p ∈ O, (O.erase p).card = (tt - 1) := fun p hp => by
    have e1 := card_erase_of_mem hp
    omega
  have hadjA : ∀ p ∈ O, ∀ x ∈ O.erase p, G.Adj p x := fun p hp x hx =>
    hOO p hp x (mem_erase.mp hx).2 (Ne.symm (mem_erase.mp hx).1)
  have h7 : ∀ p ∈ O, degIn G F p = (tt + tt + 1) := fun p hp => by
    have hge := seven_le_degIn (G := G) (S := F) (A := O.erase p) (B := B) (v := p) (s := s)
      (t := t) (fun x hx => hOF (mem_erase.mp hx).2) hBF hs ht (hdis p) (hc2 p hp) hB3
      (fun h' => htO (mem_erase.mp h').2) htB (fun h' => hsO (mem_erase.mp h').2) hsB hst
      (hadjA p hp) (hOBadj p hp) (hOs p hp) (hOt p hp)
    have hle := hΔ p (hOF hp)
    omega
  have hnb : ∀ p ∈ O, ∀ x ∈ F, G.Adj p x → x = s ∨ x = t ∨ x ∈ O.erase p ∨ x ∈ B :=
    fun p hp => nbr_of_seven (fun x hx => hOF (mem_erase.mp hx).2) hBF hs ht (hdis p)
      (hc2 p hp) hB3 (fun h' => htO (mem_erase.mp h').2) htB
      (fun h' => hsO (mem_erase.mp h').2) hsB hst (hadjA p hp) (hOBadj p hp) (hOs p hp)
      (hOt p hp) (hΔ p (hOF hp))
  obtain ⟨o1, ho1, hr1⟩ := hone
  have hrem : ∀ p ∈ O, ColOn G (F.erase p) (tt + tt) := by
    intro p hp
    by_cases hpo : p = o1
    · rw [hpo]; exact hr1
    · refine removable_of_twin (hOF ho1) (hOF hp) (hOO o1 ho1 p hp (Ne.symm hpo)) hr1 ?_
      intro x hx hxp hax
      rcases hnb o1 ho1 x hx hax with e | e | hxO | hxB
      · rw [e]; exact (hOs p hp).symm
      · rw [e]; exact (hOt p hp).symm
      · exact hOO x (mem_erase.mp hxO).2 p hp hxp
      · exact (hOBadj p hp x hxB).symm
  exact hT O hOF ⟨fun p hp q hq hpq => hOO p (mem_coe.mp hp) q (mem_coe.mp hq) hpq, hO3⟩
    hrem h7

/-- In the merged graph a critical set meets the seven vertices of the frame in `u` at most. -/
theorem frame_drop {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1)) {Z : Finset V} (hZF : Z ⊆ F)
    (hjoin : ∀ b ∈ Z, degIn G F b = (tt + tt) → ∀ t ∈ Z, b ≠ t → G.Adj b t)
    {u w a c : V} (huZ : u ∈ Z) (hwZ : w ∈ Z) (haZ : a ∈ Z) (hcZ : c ∈ Z)
    (ha6 : degIn G F a = (tt + tt)) (hc6 : degIn G F c = (tt + tt)) (hac : a ≠ c) (hau : a ≠ u) (haw : a ≠ w)
    (hcu : c ≠ u) (hcw : c ≠ w) {Fs : Finset V} (hFsub : Fs ⊆ F.erase w)
    (hFs : Crit (merge G u w) (tt + tt) Fs) : ∀ v ∈ Z, v ≠ u → v ∉ Fs := by
  have ht3 : 3 ≤ tt := Fact.out
  have hwF := hZF hwZ
  have hFsF : Fs ⊆ F := fun x hx => (mem_erase.mp (hFsub hx)).2
  have hwFs : w ∉ Fs := fun h' => (mem_erase.mp (hFsub h')).1 rfl
  have hlowout : ∀ l ∈ F, degIn G F l = (tt + tt) → G.Adj l u → G.Adj l w → l ∉ Fs := by
    intro l _ hl6 hlu hlw hl
    have e1 := hFs.le_degIn hl
    have e2 := degIn_merge_le_of_adj (G := G) (w := w) (S := Fs) hlu
    have e3 := degIn_mono (G := G) hFsub l
    have e4 := degIn_erase_add (G := G) hwF hlw
    omega
  have haFs : a ∉ Fs :=
    hlowout a (hZF haZ) ha6 (hjoin a haZ ha6 u huZ hau) (hjoin a haZ ha6 w hwZ haw)
  have hcFs : c ∉ Fs :=
    hlowout c (hZF hcZ) hc6 (hjoin c hcZ hc6 u huZ hcu) (hjoin c hcZ hc6 w hwZ hcw)
  intro v hvZ hvu hv
  have hvw : v ≠ w := fun e => hwFs (by rw [← e]; exact hv)
  by_cases h6 : degIn G F v = (tt + tt)
  · exact hlowout v (hZF hvZ) h6 (hjoin v hvZ h6 u huZ hvu) (hjoin v hvZ h6 w hwZ hvw) hv
  · have hva : a ≠ v := fun e => h6 (by rw [← e]; exact ha6)
    have hvc : c ≠ v := fun e => h6 (by rw [← e]; exact hc6)
    have adja : G.Adj v a := (hjoin a haZ ha6 v hvZ hva).symm
    have adjc : G.Adj v c := (hjoin c hcZ hc6 v hvZ hvc).symm
    have e1 := hFs.le_degIn hv
    have e2 := degIn_merge_le (G := G) (u := u) (w := w) (v := v) (S := Fs) hvu hwFs
    have hsub : insert w Fs ⊆ (F.erase a).erase c := by
      intro x hx
      rcases mem_insert.mp hx with e | hx
      · rw [e]; exact mem_erase.mpr ⟨Ne.symm hcw, mem_erase.mpr ⟨Ne.symm haw, hwF⟩⟩
      · exact mem_erase.mpr ⟨fun e => hcFs (by rw [← e]; exact hx),
          mem_erase.mpr ⟨fun e => haFs (by rw [← e]; exact hx), hFsF hx⟩⟩
    have e3 := degIn_mono (G := G) hsub v
    have e4 := degIn_erase_add (G := G) (S := F.erase a) (v := v) (x := c)
      (mem_erase.mpr ⟨Ne.symm hac, hZF hcZ⟩) adjc
    have e5 := degIn_erase_add (G := G) (S := F) (v := v) (x := a) (hZF haZ) adja
    have e6 := hΔ v (hZF hvZ)
    omega

/-- A colouring in the merged graph of what is left of `D` after removing the frame (except `u`)
gives a colouring of `D` in `G`. -/
theorem frame_lift {F : Finset V} (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1)) {Z : Finset V} (hZF : Z ⊆ F)
    (hjoin : ∀ b ∈ Z, degIn G F b = (tt + tt) → ∀ t ∈ Z, b ≠ t → G.Adj b t)
    {u w a c : V} (huZ : u ∈ Z) (hwZ : w ∈ Z) (haZ : a ∈ Z) (hcZ : c ∈ Z)
    (ha6 : degIn G F a = (tt + tt)) (hc6 : degIn G F c = (tt + tt)) (hac : a ≠ c) (hau : a ≠ u) (haw : a ≠ w)
    (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    {D Ds : Finset V} (hD : D ⊆ F) (huD : u ∈ D) (hc : ColOn (merge G u w) Ds (tt + tt))
    (hsub : ∀ v ∈ D, v ≠ w → (v ∈ Z → v = u) → v ∈ Ds) : ColOn G D (tt + tt) := by
  have ht3 : 3 ≤ tt := Fact.out
  by_contra hn
  have h1 : ¬ ColOn (merge G u w) (D.erase w) (tt + tt) := fun hc' =>
    hn (colOn_of_merge huD huw hnadj hc')
  obtain ⟨Fs, hFsub, hFs⟩ := exists_crit (G := merge G u w) (D.erase w) h1
  have hFsub' : Fs ⊆ F.erase w := fun x hx =>
    mem_erase.mpr ⟨(mem_erase.mp (hFsub hx)).1, hD (mem_erase.mp (hFsub hx)).2⟩
  have hdrop := frame_drop hΔ hZF hjoin huZ hwZ haZ hcZ ha6 hc6 hac hau haw hcu hcw hFsub' hFs
  refine hFs.1 (hc.mono fun v hv => ?_)
  obtain ⟨hvw, hvD⟩ := mem_erase.mp (hFsub hv)
  exact hsub v hvD hvw (fun hvZ => by
    by_contra hvu
    exact hdrop v hvZ hvu hv)

/-- **Two non-adjacent vertices of the frame**, for removable vertices: a `K₇`, or their outside
neighbours are three and three, disjoint, and together a clique. -/
theorem gap_pairR {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      ¬ ColOn G' F' (tt + tt) → (∃ v ∈ F', ColOn G' (F'.erase v) (tt + tt)) →
      (∀ v ∈ F', degIn G' F' v ≤ (tt + tt + 1)) →
      (∀ T ⊆ F', G'.IsNClique tt T → (∀ v ∈ T, ColOn G' (F'.erase v) (tt + tt)) →
        (∀ v ∈ T, degIn G' F' v = (tt + tt + 1)) → False) →
      ∃ Q ⊆ F', G'.IsNClique (tt + tt + 1) Q)
    (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique (tt + 1) Q1) (hQ2 : G.IsNClique (tt + 1) Q2)
    (hrm : ∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) (tt + tt))
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = (tt + tt) → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    (∃ Q ⊆ F, G.IsNClique (tt + tt + 1) Q) ∨
      ((anchors G (F \ (Q1 ∪ Q2)) u).card = tt ∧ (anchors G (F \ (Q1 ∪ Q2)) w).card = tt ∧ Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) ∧
        ∀ p ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, ∀ q ∈ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w, p ≠ q → G.Adj p q) := by
  have ht3 : 3 ≤ tt := Fact.out
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huF := hQ1F hu
  have hwF := hQ2F hw
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have hge : ∀ v ∈ Q1 ∪ Q2, (tt + tt) ≤ degIn G F v := fun v hv => by
    by_contra hlt
    exact hF (colOn_of_degIn_lt (hrm v hv) (not_le.mp hlt))
  have hu6 : degIn G F u ≠ (tt + tt) := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ (tt + tt) := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4R hF hΔ hT hQ1F hQ1
    (fun v hv => hge v (mem_union_left _ hv)) (fun v hv => hrm v (mem_union_left _ hv)) hy1
  obtain ⟨c, hcQ2, hcy, hc6⟩ := exists_low_of_k4R hF hΔ hT hQ2F hQ2
    (fun v hv => hge v (mem_union_right _ hv)) (fun v hv => hrm v (mem_union_right _ hv)) hy2
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hcZ : c ∈ Q1 ∪ Q2 := mem_union_right _ hcQ2
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hac : a ≠ c := fun e => hay (hnot12 a haQ1 (by rw [e]; exact hcQ2))
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have hcu : c ≠ u := fun e => hu6 (by rw [← e]; exact hc6)
  have hcw : c ≠ w := fun e => hw6 (by rw [← e]; exact hc6)
  have hcQ1 : c ∉ Q1 := fun h' => hcy (hnot12 c h' hcQ2)
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  have lift : ∀ (D Ds : Finset V), D ⊆ F → u ∈ D → ColOn (merge G u w) Ds (tt + tt) →
      (∀ v ∈ D, v ≠ w → (v ∈ Q1 ∪ Q2 → v = u) → v ∈ Ds) → ColOn G D (tt + tt) :=
    fun D Ds hD huD hc hs =>
      frame_lift hΔ hZF hjoin huZ hwZ haZ hcZ ha6 hc6 hac hau haw hcu hcw huw hnadj hD huD hc hs
  obtain ⟨Js, hJs⟩ : ∃ Js : Finset V, Js = insert u (F \ (Q1 ∪ Q2)) := ⟨_, rfl⟩
  have hmemJs : ∀ x, x ∈ Js ↔ x = u ∨ (x ∈ F ∧ x ∉ Q1 ∪ Q2) := fun x => by
    rw [hJs, mem_insert, mem_sdiff]
  have huJs : u ∈ Js := (hmemJs u).mpr (Or.inl rfl)
  have hJsF : Js ⊆ F := fun x hx => by
    rcases (hmemJs x).mp hx with e | ⟨hxF, -⟩
    · rw [e]; exact huF
    · exact hxF
  have hwJs : w ∉ Js := fun h' => by
    rcases (hmemJs w).mp h' with e | ⟨-, hwn⟩
    · exact huw e.symm
    · exact hwn hwZ
  have hJsO : ∀ x ∈ Js, x ≠ u → x ∈ F \ (Q1 ∪ Q2) := fun x hx hxu => by
    rcases (hmemJs x).mp hx with e | ⟨hxF, hxn⟩
    · exact absurd e hxu
    · exact mem_sdiff.mpr ⟨hxF, hxn⟩
  have hJs_not : ¬ ColOn (merge G u w) Js (tt + tt) := fun hc =>
    hF (lift F Js (Finset.Subset.refl F) huF hc (fun v hv _ hz => by
      by_cases hvZ : v ∈ Q1 ∪ Q2
      · exact (hmemJs v).mpr (Or.inl (hz hvZ))
      · exact (hmemJs v).mpr (Or.inr ⟨hv, hvZ⟩)))
  have hu_rem : ∃ v ∈ Js, ColOn (merge G u w) (Js.erase v) (tt + tt) := by
    refine ⟨u, huJs, ?_⟩
    obtain ⟨col, hlt, hne⟩ := hrm y (mem_union_left _ hy1)
    have hin : ∀ x ∈ Js.erase u, x ∈ F.erase y := fun x hx => by
      obtain ⟨hxu, hxJ⟩ := mem_erase.mp hx
      have hxO := mem_sdiff.mp (hJsO x hxJ hxu)
      exact mem_erase.mpr ⟨fun e => hxO.2 (by rw [e]; exact mem_union_left _ hy1), hxO.1⟩
    exact ⟨col, fun x hx => hlt x (hin x hx), fun p hp q hq hpq => hne p (hin p hp) q (hin q hq)
      ((merge_adj_of_ne (mem_erase.mp hp).1 (mem_erase.mp hq).1).mp hpq)⟩
  have hZu : (tt + 1) ≤ degIn G (Q1 ∪ Q2) u := by
    have hle : (insert c (Q1.erase u)).card ≤ degIn G (Q1 ∪ Q2) u :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hcZ
        · exact mem_union_left _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin c hcZ hc6 u huZ hcu).symm
        · exact hQ1.1 (mem_coe.mpr hu) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert c (Q1.erase u)).card = (Q1.erase u).card + 1 :=
      card_insert_of_notMem (fun h' => hcQ1 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hu
    have c3 := hQ1.2
    omega
  have hZw : (tt + 1) ≤ degIn G (Q1 ∪ Q2) w := by
    have hle : (insert a (Q2.erase w)).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact haZ
        · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
        · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
            (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c2 := card_erase_of_mem hw
    have c3 := hQ2.2
    omega
  have e4 := degIn_sdiff_add (G := G) hZF u
  have e5 := degIn_sdiff_add (G := G) hZF w
  have e6 := hΔ u huF
  have e7 := hΔ w hwF
  have r1 : degIn G (F \ (Q1 ∪ Q2)) u = (anchors G (F \ (Q1 ∪ Q2)) u).card := rfl
  have r2 : degIn G (F \ (Q1 ∪ Q2)) w = (anchors G (F \ (Q1 ∪ Q2)) w).card := rfl
  have hOu3 : (anchors G (F \ (Q1 ∪ Q2)) u).card ≤ tt := by omega
  have hOw3 : (anchors G (F \ (Q1 ∪ Q2)) w).card ≤ tt := by omega
  have hanch : anchors (merge G u w) Js u ⊆ anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w := by
    intro x hx
    obtain ⟨hxJ, hadj⟩ := mem_anchors.mp hx
    rw [merge_adj] at hadj
    obtain ⟨hne, hadj⟩ := hadj
    have hxO := hJsO x hxJ (Ne.symm hne)
    rcases hadj with h' | ⟨-, h'⟩ | ⟨e, -⟩
    · exact mem_union_left _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact mem_union_right _ (mem_anchors.mpr ⟨hxO, h'⟩)
    · exact absurd e.symm hne
  have e2 := card_le_card hanch
  have e3 := card_union_le (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w)
  have r3 : degIn (merge G u w) Js u = (anchors (merge G u w) Js u).card := rfl
  have hdegu : degIn (merge G u w) Js u ≤ (tt + tt) := by omega
  have hdeg' : ∀ v ∈ Js, v ≠ u → degIn (merge G u w) Js v ≤ degIn G F v := fun v _ hvu =>
    le_trans (degIn_merge_le (G := G) hvu hwJs)
      (degIn_mono (G := G) (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hwF
        · exact hJsF hx) v)
  have hcardlt : Js.card < F.card := by
    have hsubw : Js ⊆ F.erase w := fun x hx =>
      mem_erase.mpr ⟨fun e => hwJs (by rw [← e]; exact hx), hJsF hx⟩
    have c1 := card_le_card hsubw
    have c2 := card_erase_of_mem hwF
    have c3 : 0 < F.card := card_pos.mpr ⟨w, hwF⟩
    omega
  obtain ⟨Q', hQ'sub, hQ'⟩ := ih (merge G u w) Js hcardlt hJs_not hu_rem
    (fun v hv => by
      by_cases hvu : v = u
      · rw [hvu]; omega
      · exact le_trans (hdeg' v hv hvu) (hΔ v (hJsF hv)))
    (fun T hTJ hTc hTr hTd => by
      have hTu : ∀ v ∈ T, v ≠ u := fun v hv e => by
        have dv := hTd v hv
        rw [e] at dv
        omega
      have up : ∀ v ∈ Js, v ≠ u → degIn (merge G u w) Js v = (tt + tt + 1) → degIn G F v = (tt + tt + 1) :=
        fun v hv hvu dv => by
          have a1 := hdeg' v hv hvu
          have a2 := hΔ v (hJsF hv)
          omega
      have rem : ∀ v ∈ Js, v ≠ u → ColOn (merge G u w) (Js.erase v) (tt + tt) →
          ColOn G (F.erase v) (tt + tt) := fun v _ hvu hcv =>
        lift (F.erase v) (Js.erase v) (erase_subset v F) (mem_erase.mpr ⟨Ne.symm hvu, huF⟩) hcv
          (fun t ht _ hz' => by
            obtain ⟨htv, htF⟩ := mem_erase.mp ht
            refine mem_erase.mpr ⟨htv, ?_⟩
            by_cases htZ : t ∈ Q1 ∪ Q2
            · exact (hmemJs t).mpr (Or.inl (hz' htZ))
            · exact (hmemJs t).mpr (Or.inr ⟨htF, htZ⟩))
      exact hT T (hTJ.trans hJsF)
        ⟨fun p hp q hq hpq => (merge_adj_of_ne (hTu p (mem_coe.mp hp))
          (hTu q (mem_coe.mp hq))).mp (hTc.1 hp hq hpq), hTc.2⟩
        (fun v hv => rem v (hTJ hv) (hTu v hv) (hTr v hv))
        (fun v hv => up v (hTJ hv) (hTu v hv) (hTd v hv)))
  by_cases huQ : u ∈ Q'
  · right
    have hsubQ : Q'.erase u ⊆ anchors (merge G u w) Js u := fun x hx => by
      obtain ⟨hxu, hxQ⟩ := mem_erase.mp hx
      exact mem_anchors.mpr ⟨hQ'sub hxQ,
        hQ'.1 (mem_coe.mpr huQ) (mem_coe.mpr hxQ) (Ne.symm hxu)⟩
    have c1 := card_le_card (hsubQ.trans hanch)
    have c2 := card_erase_of_mem huQ
    have c3 := hQ'.2
    have hA : (anchors G (F \ (Q1 ∪ Q2)) u).card = tt := by omega
    have hB : (anchors G (F \ (Q1 ∪ Q2)) w).card = tt := by omega
    have hUc : (anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w).card = (tt + tt) := by omega
    have hdisjO : Disjoint (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← card_eq_zero]
      have e8 := card_union_add_card_inter (anchors G (F \ (Q1 ∪ Q2)) u) (anchors G (F \ (Q1 ∪ Q2)) w)
      omega
    have heq : Q'.erase u = anchors G (F \ (Q1 ∪ Q2)) u ∪ anchors G (F \ (Q1 ∪ Q2)) w :=
      eq_of_subset_of_card_le (hsubQ.trans hanch) (by omega)
    refine ⟨hA, hB, hdisjO, fun p hp q hq hpq => ?_⟩
    rw [← heq] at hp hq
    obtain ⟨hpu, hpQ⟩ := mem_erase.mp hp
    obtain ⟨hqu, hqQ⟩ := mem_erase.mp hq
    exact (merge_adj_of_ne hpu hqu).mp (hQ'.1 (mem_coe.mpr hpQ) (mem_coe.mpr hqQ) hpq)
  · left
    refine ⟨Q', hQ'sub.trans hJsF, fun p hp q hq hpq => ?_, hQ'.2⟩
    exact (merge_adj_of_ne (fun e => huQ (by rw [← e]; exact mem_coe.mp hp))
      (fun e => huQ (by rw [← e]; exact mem_coe.mp hq))).mp (hQ'.1 hp hq hpq)

/-- The frame is impossible unless there is a `K₇`. -/
theorem gap_falseR {F : Finset V}
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj] (F' : Finset V), F'.card < F.card →
      ¬ ColOn G' F' (tt + tt) → (∃ v ∈ F', ColOn G' (F'.erase v) (tt + tt)) →
      (∀ v ∈ F', degIn G' F' v ≤ (tt + tt + 1)) →
      (∀ T ⊆ F', G'.IsNClique tt T → (∀ v ∈ T, ColOn G' (F'.erase v) (tt + tt)) →
        (∀ v ∈ T, degIn G' F' v = (tt + tt + 1)) → False) →
      ∃ Q ⊆ F', G'.IsNClique (tt + tt + 1) Q)
    (hF : ¬ ColOn G F (tt + tt)) (hΔ : ∀ u ∈ F, degIn G F u ≤ (tt + tt + 1))
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False)
    {y : V} {Q1 Q2 : Finset V} (hy1 : y ∈ Q1) (hy2 : y ∈ Q2) (hQ1F : Q1 ⊆ F) (hQ2F : Q2 ⊆ F)
    (hint : Q1 ∩ Q2 = {y}) (hQ1 : G.IsNClique (tt + 1) Q1) (hQ2 : G.IsNClique (tt + 1) Q2)
    (hrm : ∀ v ∈ Q1 ∪ Q2, ColOn G (F.erase v) (tt + tt))
    (hjoin : ∀ b ∈ Q1 ∪ Q2, degIn G F b = (tt + tt) → ∀ t ∈ Q1 ∪ Q2, b ≠ t → G.Adj b t)
    {u w : V} (hu : u ∈ Q1) (hw : w ∈ Q2) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ∃ Q ⊆ F, G.IsNClique (tt + tt + 1) Q := by
  have ht3 : 3 ≤ tt := Fact.out
  have hZF : Q1 ∪ Q2 ⊆ F := union_subset hQ1F hQ2F
  have huZ : u ∈ Q1 ∪ Q2 := mem_union_left _ hu
  have hwZ : w ∈ Q1 ∪ Q2 := mem_union_right _ hw
  have huF := hQ1F hu
  have hwF := hQ2F hw
  have hge : ∀ v ∈ Q1 ∪ Q2, (tt + tt) ≤ degIn G F v := fun v hv => by
    by_contra hlt
    exact hF (colOn_of_degIn_lt (hrm v hv) (not_le.mp hlt))
  rcases gap_pairR ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu hw huw hnadj with
    hK | ⟨hA, hB, hdAB, hclAB⟩
  · exact hK
  have hu6 : degIn G F u ≠ (tt + tt) := fun h6 => hnadj (hjoin u huZ h6 w hwZ huw)
  have hw6 : degIn G F w ≠ (tt + tt) := fun h6 => hnadj (hjoin w hwZ h6 u huZ (Ne.symm huw)).symm
  have hu7 : degIn G F u = (tt + tt + 1) := by
    have a1 := hΔ u huF
    have a2 := hge u huZ
    omega
  have hw7 : degIn G F w = (tt + tt + 1) := by
    have a1 := hΔ w hwF
    have a2 := hge w hwZ
    omega
  obtain ⟨a, haQ1, hay, ha6⟩ := exists_low_of_k4R hF hΔ hT hQ1F hQ1
    (fun v hv => hge v (mem_union_left _ hv)) (fun v hv => hrm v (mem_union_left _ hv)) hy1
  have haZ : a ∈ Q1 ∪ Q2 := mem_union_left _ haQ1
  have hnot12 : ∀ x, x ∈ Q1 → x ∈ Q2 → x = y := fun x hx1 hx2 => by
    have hm : x ∈ Q1 ∩ Q2 := mem_inter.mpr ⟨hx1, hx2⟩
    rw [hint] at hm
    exact mem_singleton.mp hm
  have hau : a ≠ u := fun e => hu6 (by rw [← e]; exact ha6)
  have haw : a ≠ w := fun e => hw6 (by rw [← e]; exact ha6)
  have huy : u ≠ y := fun e =>
    hnadj (hQ2.1 (mem_coe.mpr (by rw [e]; exact hy2)) (mem_coe.mpr hw) huw)
  obtain ⟨u', hu'Q1, hu'y, hu'a, hu'u⟩ : ∃ v ∈ Q1, v ≠ y ∧ v ≠ a ∧ v ≠ u := by
    have hpos : 0 < (((Q1.erase y).erase a).erase u).card := by
      have c1 := card_erase_of_mem hy1
      have c2 := card_erase_of_mem (mem_erase.mpr ⟨hay, haQ1⟩)
      have c3 := card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hau, mem_erase.mpr ⟨huy, hu⟩⟩)
      have c4 := hQ1.2
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hv1 := mem_erase.mp hv
    have hv2 := mem_erase.mp hv1.2
    have hv3 := mem_erase.mp hv2.2
    exact ⟨v, hv3.2, hv3.1, hv2.1, hv1.1⟩
  have haQ2 : a ∉ Q2 := fun h' => hay (hnot12 a haQ1 h')
  have hu'Q2 : u' ∉ Q2 := fun h' => hu'y (hnot12 u' hu'Q1 h')
  have hu'Z : u' ∈ Q1 ∪ Q2 := mem_union_left _ hu'Q1
  have dZ : ∀ v, degIn G F v = (tt + tt + 1) → (anchors G (F \ (Q1 ∪ Q2)) v).card = tt →
      degIn G (Q1 ∪ Q2) v ≤ (tt + 1) := fun v h7 h3 => by
    have e := degIn_sdiff_add (G := G) hZF v
    have rr : degIn G (F \ (Q1 ∪ Q2)) v = (anchors G (F \ (Q1 ∪ Q2)) v).card := rfl
    omega
  have hnadj' : ¬ G.Adj u' w := by
    intro hadj
    have hle : (insert u' (insert a (Q2.erase w))).card ≤ degIn G (Q1 ∪ Q2) w :=
      card_le_degIn (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hu'Z
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact haZ
          · exact mem_union_right _ (mem_erase.mp hx).2)
        (fun x hx => by
        rcases mem_insert.mp hx with e | hx
        · rw [e]; exact hadj.symm
        · rcases mem_insert.mp hx with e | hx
          · rw [e]; exact (hjoin a haZ ha6 w hwZ haw).symm
          · exact hQ2.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp hx).2)
              (Ne.symm (mem_erase.mp hx).1))
    have c1 : (insert u' (insert a (Q2.erase w))).card = (insert a (Q2.erase w)).card + 1 :=
      card_insert_of_notMem (fun h' => (mem_insert.mp h').elim hu'a
        (fun h'' => hu'Q2 (mem_erase.mp h'').2))
    have c2 : (insert a (Q2.erase w)).card = (Q2.erase w).card + 1 :=
      card_insert_of_notMem (fun h' => haQ2 (mem_erase.mp h').2)
    have c3 := card_erase_of_mem hw
    have c4 := hQ2.2
    have c5 := dZ w hw7 hB
    omega
  have hu'w : u' ≠ w := fun e => hu'Q2 (by rw [e]; exact hw)
  rcases gap_pairR ih hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu'Q1 hw hu'w hnadj'
    with hK | ⟨hA', -, hdA'B, hclA'B⟩
  · exact hK
  exfalso
  have hmem : ∀ (v p : V), p ∈ anchors G (F \ (Q1 ∪ Q2)) v →
      p ∈ F ∧ p ∉ Q1 ∪ Q2 ∧ G.Adj v p := fun v p hp =>
    ⟨(mem_sdiff.mp (mem_anchors.mp hp).1).1, (mem_sdiff.mp (mem_anchors.mp hp).1).2,
      (mem_anchors.mp hp).2⟩
  by_cases hsub : anchors G (F \ (Q1 ∪ Q2)) u' ⊆ anchors G (F \ (Q1 ∪ Q2)) u
  · have hEq : anchors G (F \ (Q1 ∪ Q2)) u' = anchors G (F \ (Q1 ∪ Q2)) u := eq_of_subset_of_card_le hsub (by omega)
    exact block_false hΔ hT (O := anchors G (F \ (Q1 ∪ Q2)) u) (B := anchors G (F \ (Q1 ∪ Q2)) w) (s := u) (t := u')
      (fun p hp => (hmem u p hp).1) (fun p hp => (hmem w p hp).1) huF (hQ1F hu'Q1)
      (Ne.symm hu'u) hA hB hdAB (fun h' => (hmem u u h').2.1 huZ)
      (fun h' => (hmem w u h').2.1 huZ) (fun h' => (hmem u u' h').2.1 hu'Z)
      (fun h' => (hmem w u' h').2.1 hu'Z)
      (fun p hp q hq hpq => hclAB p (mem_union_left _ hp) q (mem_union_left _ hq) hpq)
      (fun p hp q hq => hclAB p (mem_union_left _ hp) q (mem_union_right _ hq)
        (fun e => Finset.disjoint_left.mp hdAB hp (by rw [e]; exact hq)))
      (fun p hp => (hmem u p hp).2.2.symm)
      (fun p hp => (hmem u' p (by rw [hEq]; exact hp)).2.2.symm)
      (exists_removable_outside hF huF (hrm u huZ) (dZ u hu7 hA)
        (fun p hp q hq hpq => hclAB p (mem_union_left _ hp) q (mem_union_left _ hq) hpq))
  · obtain ⟨x0, hx0, hx0n⟩ := not_subset.mp hsub
    have hx0w : x0 ∉ anchors G (F \ (Q1 ∪ Q2)) w := fun h' => Finset.disjoint_left.mp hdA'B hx0 h'
    exact block_false hΔ hT (O := anchors G (F \ (Q1 ∪ Q2)) w) (B := anchors G (F \ (Q1 ∪ Q2)) u) (s := w) (t := x0)
      (fun p hp => (hmem w p hp).1) (fun p hp => (hmem u p hp).1) hwF (hmem u' x0 hx0).1
      (fun e => (hmem u' x0 hx0).2.1 (by rw [← e]; exact hwZ)) hB hA hdAB.symm
      (fun h' => (hmem w w h').2.1 hwZ) (fun h' => (hmem u w h').2.1 hwZ) hx0w hx0n
      (fun p hp q hq hpq => hclAB p (mem_union_right _ hp) q (mem_union_right _ hq) hpq)
      (fun p hp q hq => hclAB p (mem_union_right _ hp) q (mem_union_left _ hq)
        (fun e => Finset.disjoint_left.mp hdAB hq (by rw [← e]; exact hp)))
      (fun p hp => (hmem w p hp).2.2.symm)
      (fun p hp => hclA'B p (mem_union_right _ hp) x0 (mem_union_left _ hx0)
        (fun e => hx0w (by rw [← e]; exact hp)))
      (exists_removable_outside hF hwF (hrm w hwZ) (dZ w hw7 hB)
        (fun p hp q hq hpq => hclAB p (mem_union_right _ hp) q (mem_union_right _ hq) hpq))

/-- Rabern's theorem at seven colours for removable vertices, by induction on the size. -/
theorem rabern_removable_aux : ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset V), F.card ≤ n → ¬ ColOn G F (tt + tt) → (∃ v ∈ F, ColOn G (F.erase v) (tt + tt)) →
    (∀ u ∈ F, degIn G F u ≤ (tt + tt + 1)) →
    (∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = (tt + tt + 1)) → False) →
    ∃ Q ⊆ F, G.IsNClique (tt + tt + 1) Q := by
  have ht3 : 3 ≤ tt := Fact.out
  intro n
  induction n with
  | zero =>
    intro G inst F hn hF _ _ _
    exact (hF (colOn_of_card_le (by omega))).elim
  | succ n ih =>
    intro G inst F hn hF hrem hΔ hT
    obtain ⟨y, Q1, Q2, hy1, hy2, hQ1F, hQ2F, hint, hQ1, hQ2, -, hrm, hjoin⟩ :=
      exists_low_joinedR hF hrem hΔ hT
    by_cases hall : ∀ u ∈ Q1, ∀ w ∈ Q2, u ≠ w → G.Adj u w
    · have hZc : G.IsClique ((Q1 ∪ Q2 : Finset V) : Set V) := by
        intro p hp q hq hpq
        rcases mem_union.mp (mem_coe.mp hp) with hp1 | hp2
        · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
          · exact hQ1.1 (mem_coe.mpr hp1) (mem_coe.mpr hq1) hpq
          · exact hall p hp1 q hq2 hpq
        · rcases mem_union.mp (mem_coe.mp hq) with hq1 | hq2
          · exact (hall q hq1 p hp2 (Ne.symm hpq)).symm
          · exact hQ2.1 (mem_coe.mpr hp2) (mem_coe.mpr hq2) hpq
      have hcard : (Q1 ∪ Q2).card = (tt + tt + 1) := by
        have e1 := card_union_add_card_inter Q1 Q2
        rw [hint, card_singleton, hQ1.2, hQ2.2] at e1
        omega
      exact ⟨Q1 ∪ Q2, union_subset hQ1F hQ2F, hZc, hcard⟩
    · push Not at hall
      obtain ⟨u, hu, w, hw, huw, hnadj⟩ := hall
      exact gap_falseR (by
        intro G' inst' F' hlt
        exact ih G' F' (by omega)) hF hΔ hT hy1 hy2 hQ1F hQ2F hint hQ1 hQ2 hrm hjoin hu hw huw
        hnadj

end Gen

/-- **Rabern's theorem for `2 tt + 1` colours, for removable vertices** (`tt ≥ 3`).  Let `F` be not
`2 tt`-colourable, with a vertex whose removal leaves it `2 tt`-colourable, and every vertex with at
most `2 tt + 1` neighbours in `F`.  If no `tt` pairwise adjacent vertices have `2 tt + 1`
neighbours in `F` each and can each be removed leaving `F` `2 tt`-colourable, then `F` contains a
clique on `2 tt + 1` vertices. -/
theorem rabern_removable (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
    (hF : ¬ ColOn G F (tt + tt)) (hrem : ∃ v ∈ F, ColOn G (F.erase v) (tt + tt))
    (hΔ : ∀ u ∈ F, degIn G F u ≤ tt + tt + 1)
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, ColOn G (F.erase v) (tt + tt)) →
      (∀ v ∈ T, degIn G F v = tt + tt + 1) → False) :
    ∃ Q ⊆ F, G.IsNClique (tt + tt + 1) Q :=
  Gen.rabern_removable_aux F.card G F le_rfl hF hrem hΔ hT

/-- **Rabern's theorem for `2 tt + 1` colours** (`tt ≥ 3`; Rabern, *Partitioning and coloring with
degree constraints*; Kostochka, Rabern, Stiebitz).  A set that is not `2 tt`-colourable, all of
whose proper subsets are, with at most `2 tt + 1` neighbours inside per vertex and no `tt` pairwise
adjacent vertices with `2 tt + 1`, is a clique on `2 tt + 1` vertices. -/
theorem rabern_critical (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V)
    (hF : Crit G (tt + tt) F) (hΔ : ∀ u ∈ F, degIn G F u ≤ tt + tt + 1)
    (hT : ∀ T ⊆ F, G.IsNClique tt T → (∀ v ∈ T, degIn G F v = tt + tt + 1) → False) :
    G.IsNClique (tt + tt + 1) F := by
  obtain ⟨v0, hv0⟩ := hF.nonempty
  obtain ⟨Q, hQF, hQ⟩ := rabern_removable G F hF.1 ⟨v0, hv0, hF.2 v0 hv0⟩ hΔ
    (fun T hTF hTc _ hTd => hT T hTF hTc hTd)
  have hFQ : F ⊆ Q := by
    intro v hv
    by_contra hvQ
    have hsub : Q ⊆ F.erase v := fun z hz =>
      mem_erase.mpr ⟨fun e => hvQ (by rw [← e]; exact hz), hQF hz⟩
    have hle := card_clique_le (hF.2 v hv) hsub hQ.1
    have hc := hQ.2
    omega
  have hEq : F = Q := subset_antisymm hFQ hQF
  rw [hEq]
  exact hQ

end General

/-- **The Borodin–Kostochka conjecture at Δ = 9 for graphs whose vertices of degree nine contain no
`K₄`** (Rabern; Kostochka, Rabern, Stiebitz).  If every degree is at most nine and `G` is not
8-colourable, then `G` contains a `K₉` or four pairwise adjacent vertices of degree nine. -/
theorem k9_or_high_k4 (hΔ : ∀ v, G.degree v ≤ 9) (hno : ¬ G.Colorable 8) :
    (∃ Q : Finset V, G.IsNClique 9 Q) ∨
      ∃ T : Finset V, G.IsNClique 4 T ∧ ∀ v ∈ T, G.degree v = 9 := by
  by_cases hex : ∃ T : Finset V, G.IsNClique 4 T ∧ ∀ v ∈ T, G.degree v = 9
  · exact Or.inr hex
  left
  rw [← colOn_univ_iff] at hno
  obtain ⟨U, -, hU⟩ := exists_crit univ hno
  haveI : Fact (3 ≤ 4) := ⟨by norm_num⟩
  have hdeg : ∀ v ∈ U, degIn G U v ≤ 4 + 4 + 1 := fun v _ =>
    le_trans (degIn_le_degree _ _) (hΔ v)
  exact ⟨U, rabern_critical (tt := 4) G U hU hdeg (fun T _ hTc hTd => hex ⟨T, hTc, fun v hv => by
    have a1 := hTd v hv
    have a2 := degIn_le_degree (G := G) U v
    have a3 := hΔ v
    omega⟩)⟩

/-- **The Borodin–Kostochka conjecture for every odd maximum degree at least seven, for graphs
whose vertices of maximum degree contain no clique on half of them** (Kostochka, Rabern, Stiebitz;
Rabern).  Let `tt ≥ 3`.  If every degree is at most `2 tt + 1` and `G` is not `2 tt`-colourable,
then `G` contains a clique on `2 tt + 1` vertices, or `tt` pairwise adjacent vertices of degree
`2 tt + 1`. -/
theorem bk_odd_or_high_clique {tt : ℕ} (ht : 3 ≤ tt) (hΔ : ∀ v, G.degree v ≤ tt + tt + 1)
    (hno : ¬ G.Colorable (tt + tt)) :
    (∃ Q : Finset V, G.IsNClique (tt + tt + 1) Q) ∨
      ∃ T : Finset V, G.IsNClique tt T ∧ ∀ v ∈ T, G.degree v = tt + tt + 1 := by
  by_cases hex : ∃ T : Finset V, G.IsNClique tt T ∧ ∀ v ∈ T, G.degree v = tt + tt + 1
  · exact Or.inr hex
  left
  rw [← colOn_univ_iff] at hno
  obtain ⟨U, -, hU⟩ := exists_crit univ hno
  haveI : Fact (3 ≤ tt) := ⟨ht⟩
  have hdeg : ∀ v ∈ U, degIn G U v ≤ tt + tt + 1 := fun v _ =>
    le_trans (degIn_le_degree _ _) (hΔ v)
  exact ⟨U, rabern_critical G U hU hdeg (fun T _ hTc hTd => hex ⟨T, hTc, fun v hv => by
    have a1 := hTd v hv
    have a2 := degIn_le_degree (G := G) U v
    have a3 := hΔ v
    omega⟩)⟩

end BK9.Split
