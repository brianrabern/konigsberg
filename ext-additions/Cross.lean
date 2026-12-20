import BK9.Partition

/-!
# Moving a vertex across the two sides

An addition to `proofs/k6-free` of `github.com/cvlessis/bkdb` (commit `a55194f`); put this file at
`BK9/Cross.lean` there.  It uses only `BK9/Partition.lean`.

`BK9/Partition.lean` moves the hole inside one side (`Feasible.move_left`, `Feasible.move_right`).
Here a vertex `v` of `A` is moved to `R` when `R + v` is still 3-colourable.  The cost
`e(A) + e(R) - 2|A|` changes by `d_R(v) - d_A(v) + 2`, so at an optimum `d_A(v) ≤ d_R(v) + 2`.
With `Δ ≤ 9` this bounds the degree in `J = A + h` of **every** vertex of `J`, removable or not:

* `Optimal.degIn_J_le_six`: every vertex of `J` has at most six neighbours in `J`;
* `Optimal.degIn_R_of_six`: a vertex of `A` with six neighbours in `J` has exactly three in `R`;
* `Optimal.exists_crit_five_six`: `J` has a vertex-critical subset `S` (not 5-colourable, every
  `S - v` is) in which every vertex has five or six neighbours.

So `G[S]` is a 6-critical graph of maximum degree at most 6: the setting of the theorems of
Gallai, Kostochka–Yancey and Kostochka–Rabern–Stiebitz on critical graphs with `χ = Δ`.
-/

open Finset

namespace BK9.K6Free

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {U A R : Finset V} {h : V}

omit [DecidableRel G.Adj] in
/-- Moving a vertex of `A` across: if `R + v` is 3-colourable then `(h, A - v, R + v)` is a
state. -/
theorem Feasible.cross (hf : Feasible G U h A R) {v : V} (hv : v ∈ A)
    (hc : ColOn G (insert v R) 3) : Feasible G U h (A.erase v) (insert v R) := by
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

/-- The cost after moving `v` from `A` to `R`. -/
theorem cost_cross {v : V} (hv : v ∈ A) (hvR : v ∉ R) :
    cost G (A.erase v) (insert v R) + 2 * (degIn G A v : ℤ)
      = cost G A R + 2 * (degIn G R v : ℤ) + 4 := by
  have h1 := e2_erase (G := G) hv
  have h2 := e2_insert (G := G) hvR
  have h3 : (A.erase v).card + 1 = A.card := card_erase_add_one hv
  unfold cost
  omega

/-- At an optimum, a vertex of `A` that could join `R` has at most two more neighbours in `A`
than in `R`. -/
theorem Optimal.degIn_cross_le (ho : Optimal G U h A R) {v : V} (hv : v ∈ A)
    (hc : ColOn G (insert v R) 3) : degIn G A v ≤ degIn G R v + 2 := by
  have hvR : v ∉ R := disjoint_left.mp ho.1.2.2.1 hv
  have h1 := ho.2 _ _ _ (ho.1.cross hv hc)
  have h2 := cost_cross (G := G) hv hvR
  omega

variable [Fintype V]

/-- The neighbours of a vertex of `A` in `J = A + h` and in `R` are at most its degree. -/
theorem Feasible.degIn_J_add_le (hf : Feasible G U h A R) (v : V) :
    degIn G (insert h A) v + degIn G R v ≤ G.degree v := by
  have hdis : Disjoint (insert h A) R :=
    disjoint_insert_left.mpr ⟨hf.notMem_right, hf.2.2.1⟩
  rw [← degIn_union hdis]
  exact degIn_le_degree _ _

/-- A vertex of `A` that cannot join `R` has at least three neighbours in `R`. -/
theorem Feasible.three_le_of_not_colOn (hf : Feasible G U h A R) {v : V} (hv : v ∈ A)
    (hc : ¬ ColOn G (insert v R) 3) : 3 ≤ degIn G R v := by
  have hvR : v ∉ R := disjoint_left.mp hf.2.2.1 hv
  by_contra hlt
  refine hc (colOn_of_degIn_lt (v := v) ?_ ?_)
  · rw [erase_insert hvR]
    exact hf.2.2.2.2
  · rw [degIn_insert_self]
    exact not_le.mp hlt

/-- **Every vertex of `J = A + h` has at most six neighbours in `J`**, whether or not `J - v` is
5-colourable. -/
theorem Optimal.degIn_J_le_six (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Optimal G U h A R) {v : V} (hv : v ∈ insert h A) : degIn G (insert h A) v ≤ 6 := by
  have hsum := ho.1.degIn_J_add_le v
  have h9 := hΔ v
  rcases mem_insert.mp hv with rfl | hvA
  · have h3 := ho.1.three_le hU
    omega
  · have hins : degIn G (insert h A) v = degIn G A v + if G.Adj v h then 1 else 0 :=
      degIn_insert_of_notMem ho.1.notMem_left
    by_cases hc : ColOn G (insert v R) 3
    · have h1 := ho.degIn_cross_le hvA hc
      split_ifs at hins <;> omega
    · have h3 := ho.1.three_le_of_not_colOn hvA hc
      omega

/-- A vertex of `A` with six neighbours in `J` has exactly three neighbours in `R` (and so has
degree nine). -/
theorem Optimal.degIn_R_of_six (hΔ : ∀ v, G.degree v ≤ 9) (ho : Optimal G U h A R) {v : V}
    (hvA : v ∈ A) (h6 : degIn G (insert h A) v = 6) : degIn G R v = 3 := by
  have hsum := ho.1.degIn_J_add_le v
  have h9 := hΔ v
  have hins : degIn G (insert h A) v = degIn G A v + if G.Adj v h then 1 else 0 :=
    degIn_insert_of_notMem ho.1.notMem_left
  by_cases hc : ColOn G (insert v R) 3
  · have h1 := ho.degIn_cross_le hvA hc
    split_ifs at hins <;> omega
  · have h3 := ho.1.three_le_of_not_colOn hvA hc
    omega

/-- **A 6-critical subgraph of `J` with all degrees five or six.**  `J = A + h` contains a set `S`
that is not 5-colourable, every `S - v` is, and every vertex of `S` has five or six neighbours in
`S`. -/
theorem Optimal.exists_crit_five_six (hU : Crit G 8 U) (hΔ : ∀ v, G.degree v ≤ 9)
    (ho : Optimal G U h A R) :
    ∃ S ⊆ insert h A, Crit G 5 S ∧ ∀ v ∈ S, 5 ≤ degIn G S v ∧ degIn G S v ≤ 6 := by
  obtain ⟨S, hS, hcrit⟩ := exists_crit (insert h A) (ho.1.not_colOn_left hU)
  refine ⟨S, hS, hcrit, fun v hv => ⟨?_, ?_⟩⟩
  · by_contra hlt
    exact hcrit.1 (colOn_of_degIn_lt (hcrit.2 v hv) (not_le.mp hlt))
  · exact (degIn_mono hS v).trans (ho.degIn_J_le_six hU hΔ (hS hv))

end BK9.K6Free
