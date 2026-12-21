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
  and lies in a 4-clique on each side.  (The second half, that the two cliques are joined, is not here.)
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
