import Seven.Eight

/-!
# Named colours: a stronger induction hypothesis, and what it gives at an 8-clique

The statement `NamedBelow n`: for every graph on fewer than `n` vertices with maximum degree at most 9
and no 9-clique, and every proper partial 8-colouring `c` of vertices of degree at most 8, there is a
proper 8-colouring that differs from `c` wherever `c` is defined.  With `c` empty this is the
Borodin–Kostochka statement at degree nine (`statement_of_named`).  Nothing here proves `NamedBelow`.

What is proved is what the hypothesis gives one order up.

* `absorb_eight`: if `NamedBelow` holds below the order of `G`, and `G` (maximum degree 9, no 9-clique)
  has an 8-clique `Q` such that every outside vertex has at most one neighbour in `Q` and the two
  outside neighbours of each vertex of `Q` are non-adjacent, then `G` is 8-colourable.  Proof: give the
  vertices of `Q` the eight colours as names, forbid each name at the outside neighbours of its vertex,
  colour the rest by the hypothesis, and put the names on `Q`.
* `adjacent_contacts`: so in a counterexample of fewest vertices, under that hypothesis, every 8-clique
  has a vertex whose two outside neighbours are adjacent.
* `MatchedBelow` is the variant in which vertices with the same forbidden colour may be adjacent, each
  to at most one other.  `no_eight_of_matched`: under it, a counterexample of fewest vertices has no
  8-clique at all.
-/

open Finset

namespace BK9.Reverse.Named

/-- The named-colours statement for graphs with fewer than `n` vertices. -/
def NamedBelow (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 →
    ∀ (D : Finset W) (c : W → Fin 8), (∀ v ∈ D, H.degree v ≤ 8) →
      (∀ u ∈ D, ∀ v ∈ D, H.Adj u v → c u ≠ c v) →
      ∃ φ : W → Fin 8, (∀ u v, H.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v

/-- The variant in which two adjacent vertices may have the same forbidden colour, but no vertex has
two neighbours with its own forbidden colour. -/
def MatchedBelow (n : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → (∀ w, H.degree w ≤ 9) → H.CliqueFree 9 →
    ∀ (D : Finset W) (c : W → Fin 8), (∀ v ∈ D, H.degree v ≤ 8) →
      (∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, H.Adj u v → H.Adj u w → c u = c v → c u = c w → v = w) →
      ∃ φ : W → Fin 8, (∀ u v, H.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v

/-- The matched variant is the stronger hypothesis. -/
theorem named_of_matched {n : ℕ} (h : MatchedBelow n) : NamedBelow n := by
  intro W _ _ H _ hcard hdeg hfree D c hlow hc
  exact h W H hcard hdeg hfree D c hlow
    (fun u hu v hv w _ huv _ e1 _ => absurd e1 (hc u hu v hv huv))

/-- With no forbidden colours the statement is Borodin–Kostochka at degree nine. -/
theorem statement_of_named (h : ∀ n, NamedBelow n) : Statement := by
  intro V _ _ G _ hdeg hfree
  obtain ⟨φ, hφ, -⟩ := h (Fintype.card V + 1) V G (by omega) hdeg hfree ∅ (fun _ => 0)
    (fun v hv => absurd hv (notMem_empty v)) (fun u hu => absurd hu (notMem_empty u))
  refine ⟨SimpleGraph.Coloring.mk φ ?_⟩
  intro u v huv
  exact hφ u v huv

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A colouring of the induced subgraph on `R` as a function on all of `V`. -/
theorem on_of_induce {R D : Finset V} {c : V → Fin 8} (φ' : (↑R : Set V) → Fin 8)
    (h1 : ∀ u v : (↑R : Set V), G.Adj u.1 v.1 → φ' u ≠ φ' v)
    (h2 : ∀ v : (↑R : Set V), v.1 ∈ D → φ' v ≠ c v.1) :
    ∃ φ : V → Fin 8, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → φ u ≠ φ v) ∧
      ∀ v ∈ D, v ∈ R → φ v ≠ c v := by
  refine ⟨fun v => if h : v ∈ R then φ' ⟨v, h⟩ else 0, ?_, ?_⟩
  · intro u hu v hv huv
    have e1 : (if h : u ∈ R then φ' ⟨u, h⟩ else 0) = φ' ⟨u, hu⟩ := dif_pos hu
    have e2 : (if h : v ∈ R then φ' ⟨v, h⟩ else 0) = φ' ⟨v, hv⟩ := dif_pos hv
    show (if h : u ∈ R then φ' ⟨u, h⟩ else 0) ≠ (if h : v ∈ R then φ' ⟨v, h⟩ else 0)
    rw [e1, e2]
    exact h1 ⟨u, hu⟩ ⟨v, hv⟩ huv
  · intro v hvD hv
    have e1 : (if h : v ∈ R then φ' ⟨v, h⟩ else 0) = φ' ⟨v, hv⟩ := dif_pos hv
    show (if h : v ∈ R then φ' ⟨v, h⟩ else 0) ≠ c v
    rw [e1]
    exact h2 ⟨v, hv⟩ hvD

/-- The induced subgraph on `R` has no 9-clique if `G` has none inside `R`. -/
theorem free_induce {R : Finset V} (hK : ∀ K ⊆ R, ¬ G.IsNClique 9 K) :
    (G.induce (↑R : Set V)).CliqueFree 9 := by
  intro K hcl
  refine hK (K.map (Function.Embedding.subtype _)) ?_ ?_
  · intro x hx
    obtain ⟨y, -, rfl⟩ := mem_map.mp hx
    exact y.2
  · refine ⟨?_, by rw [card_map]; exact hcl.card_eq⟩
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := mem_map.mp (mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := mem_map.mp (mem_coe.mp hb)
    exact hcl.isClique ha' hb' (fun h => hab (congrArg _ h))

/-- The hypothesis below the order of `V`, used on a proper subset of `V`. -/
theorem named_on (nc : NamedBelow (Fintype.card V)) {R : Finset V} (hR : R ≠ univ)
    (hdeg : ∀ v ∈ R, degIn G R v ≤ 9) (hK : ∀ K ⊆ R, ¬ G.IsNClique 9 K)
    {D : Finset V} (hD : D ⊆ R) (c : V → Fin 8) (hlow : ∀ v ∈ D, degIn G R v ≤ 8)
    (hc : ∀ u ∈ D, ∀ v ∈ D, G.Adj u v → c u ≠ c v) :
    ∃ φ : V → Fin 8, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v := by
  classical
  have h2 : Fintype.card (↑R : Set V) = R.card := by simp
  have h3 : R.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hR)
  obtain ⟨φ', hφ', hav'⟩ := nc _ (G.induce (↑R : Set V)) (by omega)
    (fun v => by rw [degree_induce_eq_degIn]; exact hdeg v.1 v.2) (free_induce hK)
    (univ.filter fun v : (↑R : Set V) => v.1 ∈ D) (fun v => c v.1)
    (fun v hv => by rw [degree_induce_eq_degIn]; exact hlow v.1 (mem_filter.mp hv).2)
    (fun u hu v hv huv => hc u.1 (mem_filter.mp hu).2 v.1 (mem_filter.mp hv).2 huv)
  obtain ⟨φ, h4, h5⟩ := on_of_induce (G := G) (D := D) (c := c) φ' (fun u v huv => hφ' u v huv)
    (fun v hv => hav' v (mem_filter.mpr ⟨mem_univ _, hv⟩))
  exact ⟨φ, h4, fun v hv => h5 v hv (hD hv)⟩

/-- The matched hypothesis below the order of `V`, used on a proper subset of `V`. -/
theorem matched_on (nc : MatchedBelow (Fintype.card V)) {R : Finset V} (hR : R ≠ univ)
    (hdeg : ∀ v ∈ R, degIn G R v ≤ 9) (hK : ∀ K ⊆ R, ¬ G.IsNClique 9 K)
    {D : Finset V} (hD : D ⊆ R) (c : V → Fin 8) (hlow : ∀ v ∈ D, degIn G R v ≤ 8)
    (hc : ∀ u ∈ D, ∀ v ∈ D, ∀ w ∈ D, G.Adj u v → G.Adj u w → c u = c v → c u = c w → v = w) :
    ∃ φ : V → Fin 8, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → φ u ≠ φ v) ∧ ∀ v ∈ D, φ v ≠ c v := by
  classical
  have h2 : Fintype.card (↑R : Set V) = R.card := by simp
  have h3 : R.card < Fintype.card V := by
    rw [← card_univ]; exact card_lt_card (Finset.ssubset_univ_iff.mpr hR)
  obtain ⟨φ', hφ', hav'⟩ := nc _ (G.induce (↑R : Set V)) (by omega)
    (fun v => by rw [degree_induce_eq_degIn]; exact hdeg v.1 v.2) (free_induce hK)
    (univ.filter fun v : (↑R : Set V) => v.1 ∈ D) (fun v => c v.1)
    (fun v hv => by rw [degree_induce_eq_degIn]; exact hlow v.1 (mem_filter.mp hv).2)
    (fun u hu v hv w hw huv huw e1 e2 => Subtype.ext
      (hc u.1 (mem_filter.mp hu).2 v.1 (mem_filter.mp hv).2 w.1 (mem_filter.mp hw).2 huv huw e1 e2))
  obtain ⟨φ, h4, h5⟩ := on_of_induce (G := G) (D := D) (c := c) φ' (fun u v huv => hφ' u v huv)
    (fun v hv => hav' v (mem_filter.mpr ⟨mem_univ _, hv⟩))
  exact ⟨φ, h4, fun v hv => h5 v hv (hD hv)⟩

/-- Eight names for the vertices of an 8-clique. -/
theorem exists_names {Q : Finset V} (h : Q.card = 8) :
    ∃ name : V → Fin 8, ∀ u ∈ Q, ∀ v ∈ Q, name u = name v → u = v := by
  have e := Q.equivFinOfCardEq h
  refine ⟨fun v => if hv : v ∈ Q then e ⟨v, hv⟩ else 0, fun u hu v hv huv => ?_⟩
  have e1 : (if h' : u ∈ Q then e ⟨u, h'⟩ else 0) = e ⟨u, hu⟩ := dif_pos hu
  have e2 : (if h' : v ∈ Q then e ⟨v, h'⟩ else 0) = e ⟨v, hv⟩ := dif_pos hv
  have h3 : e ⟨u, hu⟩ = e ⟨v, hv⟩ := by
    rw [← e1, ← e2]
    exact huv
  exact congrArg Subtype.val (e.injective h3)

/-- Names on the clique and a colouring of the rest that avoids each name at the outside neighbours
of its vertex give a colouring of the whole graph. -/
theorem extend_eight {Q : Finset V} (name : V → Fin 8)
    (hname : ∀ u ∈ Q, ∀ v ∈ Q, name u = name v → u = v) (φ : V → Fin 8)
    (hφ : ∀ u ∈ univ \ Q, ∀ v ∈ univ \ Q, G.Adj u v → φ u ≠ φ v)
    (hav : ∀ x, x ∉ Q → ∀ q ∈ Q, G.Adj x q → φ x ≠ name q) : G.Colorable 8 := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ Q then name v else φ v) ?_⟩
  intro u v huv
  show (if u ∈ Q then name u else φ u) ≠ (if v ∈ Q then name v else φ v)
  by_cases hu : u ∈ Q
  · by_cases hv : v ∈ Q
    · rw [if_pos hu, if_pos hv]
      exact fun h => G.ne_of_adj huv (hname u hu v hv h)
    · rw [if_pos hu, if_neg hv]
      exact fun h => hav v hv u hu huv.symm h.symm
  · by_cases hv : v ∈ Q
    · rw [if_neg hu, if_pos hv]
      exact hav u hu v hv huv
    · rw [if_neg hu, if_neg hv]
      exact hφ u (mem_sdiff.mpr ⟨mem_univ _, hu⟩) v (mem_sdiff.mpr ⟨mem_univ _, hv⟩) huv

/-- The complement of an 8-clique is a proper subset. -/
theorem ne_univ_of_eight {Q : Finset V} (hQ : G.IsNClique 8 Q) : univ \ Q ≠ univ := by
  intro h
  obtain ⟨q, hq⟩ : Q.Nonempty := card_pos.mp (by have := hQ.card_eq; omega)
  have h1 : q ∈ univ \ Q := by
    rw [h]
    exact mem_univ q
  exact (mem_sdiff.mp h1).2 hq

/-- The instance left when an 8-clique `Q` is removed: `D` is the set of outside neighbours of `Q`,
`name` names the vertices of `Q`, and `c` gives each outside neighbour the name of its vertex. -/
theorem contact_data (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    (hone : ∀ x, x ∉ Q → (Q.filter fun q => G.Adj x q).card ≤ 1) :
    ∃ (D : Finset V) (c name : V → Fin 8),
      D ⊆ univ \ Q ∧ (∀ v ∈ D, degIn G (univ \ Q) v ≤ 8) ∧
      (∀ x, x ∉ Q → ∀ q ∈ Q, G.Adj x q → x ∈ D ∧ c x = name q) ∧
      (∀ x ∈ D, x ∉ Q ∧ ∃ q ∈ Q, G.Adj x q) ∧
      (∀ u ∈ Q, ∀ v ∈ Q, name u = name v → u = v) := by
  obtain ⟨name, hinj⟩ := exists_names (V := V) hQ.card_eq
  obtain ⟨c, hc⟩ : ∃ c : V → Fin 8, ∀ x, x ∉ Q → ∀ q ∈ Q, G.Adj x q → c x = name q := by
    classical
    refine ⟨fun x => if hx : ∃ q, q ∈ Q ∧ G.Adj x q then name hx.choose else 0, ?_⟩
    intro x hx q hq hxq
    have hex : ∃ q, q ∈ Q ∧ G.Adj x q := ⟨q, hq, hxq⟩
    have e1 : (if h' : ∃ q, q ∈ Q ∧ G.Adj x q then name h'.choose else 0) = name hex.choose :=
      dif_pos hex
    have h2 : hex.choose = q :=
      card_le_one.mp (hone x hx) hex.choose (mem_filter.mpr hex.choose_spec) q
        (mem_filter.mpr ⟨hq, hxq⟩)
    exact e1.trans (congrArg name h2)
  refine ⟨(univ \ Q).filter (fun x => 0 < (Q.filter fun q => G.Adj x q).card), c, name,
    filter_subset _ _, ?_, ?_, ?_, hinj⟩
  · intro x hxD
    obtain ⟨q, hqf⟩ := card_pos.mp (mem_filter.mp hxD).2
    have hq := (mem_filter.mp hqf).1
    have hxq := (mem_filter.mp hqf).2
    have hsub : anchors G (univ \ Q) x ⊆ (G.neighborFinset x).erase q := by
      intro u hu
      have hu' := mem_anchors.mp hu
      refine mem_erase.mpr ⟨fun e => (mem_sdiff.mp hu'.1).2 (by rw [e]; exact hq), ?_⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hu'.2
    have h1 := card_le_card hsub
    rw [card_erase_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact hxq),
      SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := hdeg x
    unfold degIn
    omega
  · intro x hx q hq hxq
    exact ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hx⟩,
      card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hxq⟩⟩⟩, hc x hx q hq hxq⟩
  · intro x hxD
    obtain ⟨q, hqf⟩ := card_pos.mp (mem_filter.mp hxD).2
    exact ⟨(mem_sdiff.mp (mem_filter.mp hxD).1).2, q, (mem_filter.mp hqf).1, (mem_filter.mp hqf).2⟩

/-- **Absorption of an 8-clique.**  If the named-colours statement holds below the order of `G`, and
`G` has an 8-clique `Q` such that every outside vertex has at most one neighbour in `Q` and the outside
neighbours of each vertex of `Q` are pairwise non-adjacent, then `G` is 8-colourable. -/
theorem absorb_eight (nc : NamedBelow (Fintype.card V)) (hdeg : ∀ v, G.degree v ≤ 9)
    (hfree : G.CliqueFree 9) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    (hone : ∀ x, x ∉ Q → (Q.filter fun q => G.Adj x q).card ≤ 1)
    (hind : ∀ q ∈ Q, ∀ x, x ∉ Q → ∀ y, y ∉ Q → G.Adj q x → G.Adj q y → ¬ G.Adj x y) :
    G.Colorable 8 := by
  obtain ⟨D, c, name, hDR, hlow, hcon, hDq, hinj⟩ := contact_data hdeg hQ hone
  obtain ⟨φ, hφ, hav⟩ := named_on nc (ne_univ_of_eight hQ)
    (fun v _ => (degIn_le_degree (univ \ Q) v).trans (hdeg v)) (fun K _ hK => hfree K hK) hDR c hlow
    (by
      intro u hu v hv huv heq
      obtain ⟨huQ, qu, hqu, huq⟩ := hDq u hu
      obtain ⟨hvQ, qv, hqv, hvq⟩ := hDq v hv
      have e1 := (hcon u huQ qu hqu huq).2
      have e2 := (hcon v hvQ qv hqv hvq).2
      have e3 : qu = qv := hinj qu hqu qv hqv (by rw [← e1, ← e2]; exact heq)
      rw [← e3] at hvq
      exact hind qu hqu u huQ v hvQ huq.symm hvq.symm huv)
  exact extend_eight name hinj φ hφ (fun x hx q hq hxq => by
    have h := hcon x hx q hq hxq
    rw [← h.2]
    exact hav x h.1)

/-- Under the named-colours statement below its order, every 8-clique of a counterexample with the
fewest vertices has a vertex whose two outside neighbours are adjacent. -/
theorem adjacent_contacts (g : Minimum G) (nc : NamedBelow (Fintype.card V)) {Q : Finset V}
    (hQ : G.IsNClique 8 Q) :
    ∃ q ∈ Q, ∃ x, x ∉ Q ∧ ∃ y, y ∉ Q ∧ G.Adj q x ∧ G.Adj q y ∧ G.Adj x y := by
  by_contra hcon
  exact g.not_colorable (absorb_eight nc g.degree_le g.cliqueFree hQ
    (fun x hx => Eight.le_one_of_eight g hQ hx)
    (fun q hq x hx y hy hqx hqy hxy => hcon ⟨q, hq, x, hx, y, hy, hqx, hqy, hxy⟩))

/-- Absorption under the matched hypothesis needs no condition on the outside neighbours. -/
theorem absorb_eight_matched (nc : MatchedBelow (Fintype.card V)) (hdeg : ∀ v, G.degree v ≤ 9)
    (hfree : G.CliqueFree 9) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    (hone : ∀ x, x ∉ Q → (Q.filter fun q => G.Adj x q).card ≤ 1) : G.Colorable 8 := by
  obtain ⟨D, c, name, hDR, hlow, hcon, hDq, hinj⟩ := contact_data hdeg hQ hone
  obtain ⟨φ, hφ, hav⟩ := matched_on nc (ne_univ_of_eight hQ)
    (fun v _ => (degIn_le_degree (univ \ Q) v).trans (hdeg v)) (fun K _ hK => hfree K hK) hDR c hlow
    (by
      intro u hu v hv w hw huv huw euv euw
      obtain ⟨huQ, qu, hqu, huq⟩ := hDq u hu
      obtain ⟨hvQ, qv, hqv, hvq⟩ := hDq v hv
      obtain ⟨hwQ, qw, hqw, hwq⟩ := hDq w hw
      have e1 := (hcon u huQ qu hqu huq).2
      have e2 := (hcon v hvQ qv hqv hvq).2
      have e3 := (hcon w hwQ qw hqw hwq).2
      have e4 : qu = qv := hinj qu hqu qv hqv (by rw [← e1, ← e2]; exact euv)
      have e5 : qu = qw := hinj qu hqu qw hqw (by rw [← e1, ← e3]; exact euw)
      rw [← e4] at hvq
      rw [← e5] at hwq
      rcases Eight.out_only hdeg hQ hqu huQ hvQ (G.ne_of_adj huv) huq.symm hvq.symm hwQ hwq.symm
        with h | h
      · exact absurd h.symm (G.ne_of_adj huw)
      · exact h.symm)
  exact extend_eight name hinj φ hφ (fun x hx q hq hxq => by
    have h := hcon x hx q hq hxq
    rw [← h.2]
    exact hav x h.1)

/-- Under the matched hypothesis below its order, a counterexample with the fewest vertices has no
8-clique. -/
theorem no_eight_of_matched (g : Minimum G) (nc : MatchedBelow (Fintype.card V)) :
    G.CliqueFree 8 := by
  intro Q hQ
  exact g.not_colorable (absorb_eight_matched nc g.degree_le g.cliqueFree hQ
    (fun x hx => Eight.le_one_of_eight g hQ hx))

end BK9.Reverse.Named
