import Bridge
import Transversal

/-!
# The hitting lemma for cliques one below the degree bound

`BK9.Hit.hitting`: for `k ≥ 9`, a finite graph with all degrees at most `k + 1` and no
`(k + 1)`-clique has an independent set meeting every `k`-clique.  This is the case needed of
Rabern's lemma (J. Graph Theory 66 (2011)) and of Kostochka's reduction.

Proof.  Take a largest family `F` of pairwise disjoint `k`-cliques; every `k`-clique meets a member.
For `D` in `F` let `X D` be the vertices outside `D` lying in a `k`-clique that meets `D`; there are
at most two.  The *core* `A D` is the set of vertices of `D` adjacent to all of `X D`; it lies in
every `k`-clique meeting `D`.  Either the core has at least 8 vertices, or its vertices have no
neighbours outside `D ∪ X D`, hence none in another member of `F`.  A vertex of a `k`-clique has at
most two neighbours outside it, so `BK9.Transversal.independent_transversal` chooses pairwise
non-adjacent vertices in the big cores; any vertex will do in the others.
-/

namespace BK9.Hit

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

/-- A vertex of a `k`-clique has at most two neighbours outside it. -/
theorem outside_le_two (hdeg : ∀ v, G.degree v ≤ k + 1) {D : Finset V} (hD : G.IsNClique k D)
    {v : V} (hv : v ∈ D) : (G.neighborFinset v \ D).card ≤ 2 := by
  have h1 := card_sdiff_add_card_inter (G.neighborFinset v) D
  have h2 : (D.erase v).card ≤ (G.neighborFinset v ∩ D).card := by
    apply card_le_card
    intro u hu
    obtain ⟨huv, huD⟩ := mem_erase.mp hu
    exact mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr
      (hD.isClique (mem_coe.mpr hv) (mem_coe.mpr huD) (Ne.symm huv)), huD⟩
  have h3 : (D.erase v).card = D.card - 1 := card_erase_of_mem hv
  have h4 : D.card = k := hD.card_eq
  have h5 : (G.neighborFinset v).card ≤ k + 1 := hdeg v
  have h6 : 0 < D.card := card_pos.mpr ⟨v, hv⟩
  omega

/-- A `k`-clique that meets `D` has at most two vertices outside `D`. -/
theorem sdiff_le_two (hdeg : ∀ v, G.degree v ≤ k + 1) {D Q : Finset V} (hD : G.IsNClique k D)
    (hQ : G.IsNClique k Q) {w : V} (hwQ : w ∈ Q) (hwD : w ∈ D) : (Q \ D).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (outside_le_two G hdeg hD hwD)
  intro u hu
  obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
  have hne : w ≠ u := fun h => huD (by rw [← h]; exact hwD)
  exact mem_sdiff.mpr ⟨(G.mem_neighborFinset w u).mpr
    (hQ.isClique (mem_coe.mpr hwQ) (mem_coe.mpr huQ) hne), huD⟩

theorem inter_ge (hdeg : ∀ v, G.degree v ≤ k + 1) {D Q : Finset V} (hD : G.IsNClique k D)
    (hQ : G.IsNClique k Q) {w : V} (hwQ : w ∈ Q) (hwD : w ∈ D) : k ≤ (Q ∩ D).card + 2 := by
  have h1 := card_sdiff_add_card_inter Q D
  have h2 := sdiff_le_two G hdeg hD hQ hwQ hwD
  have h3 : Q.card = k := hQ.card_eq
  omega

/-- A vertex outside `D` in a `k`-clique meeting `D` misses at most two vertices of `D`. -/
theorem nonadj_le_two (hdeg : ∀ v, G.degree v ≤ k + 1) {D Q : Finset V} (hD : G.IsNClique k D)
    (hQ : G.IsNClique k Q) {w : V} (hwQ : w ∈ Q) (hwD : w ∈ D) {x : V} (hxQ : x ∈ Q)
    (hxD : x ∉ D) : (D.filter (fun v => ¬ G.Adj v x)).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (sdiff_le_two G hdeg hQ hD hwD hwQ)
  intro v hv
  obtain ⟨hvD, hvx⟩ := mem_filter.mp hv
  refine mem_sdiff.mpr ⟨hvD, fun hvQ => hvx ?_⟩
  have hne : v ≠ x := fun h => hxD (by rw [← h]; exact hvD)
  exact hQ.isClique (mem_coe.mpr hvQ) (mem_coe.mpr hxQ) hne

/-- If every vertex of `T` misses at most two vertices of `D`, all but `2|T|` vertices of `D` are
adjacent to all of `T`. -/
theorem common_card {D : Finset V} (T : Finset V)
    (hT : ∀ x ∈ T, (D.filter (fun v => ¬ G.Adj v x)).card ≤ 2) :
    D.card ≤ (D.filter (fun v => ∀ y ∈ T, G.Adj v y)).card + 2 * T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    have ih' := ih (fun y hy => hT y (mem_insert_of_mem hy))
    have hx2 := hT x (mem_insert_self x T)
    have hsub : D.filter (fun v => ∀ y ∈ T, G.Adj v y) ⊆
        D.filter (fun v => ∀ y ∈ insert x T, G.Adj v y) ∪ D.filter (fun v => ¬ G.Adj v x) := by
      intro v hv
      obtain ⟨hvD, hvT⟩ := mem_filter.mp hv
      by_cases h : G.Adj v x
      · refine mem_union_left _ (mem_filter.mpr ⟨hvD, ?_⟩)
        intro y hy
        rcases mem_insert.mp hy with h1 | h1
        · rw [h1]
          exact h
        · exact hvT y h1
      · exact mem_union_right _ (mem_filter.mpr ⟨hvD, h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (D.filter (fun v => ∀ y ∈ insert x T, G.Adj v y))
      (D.filter (fun v => ¬ G.Adj v x))
    have h3 : (insert x T).card = T.card + 1 := card_insert_of_notMem hx
    omega

/-- At most two vertices outside `D` lie in `k`-cliques meeting `D`. -/
theorem ext_le_two (hk : 7 ≤ k) (hdeg : ∀ v, G.degree v ≤ k + 1) {D : Finset V}
    (hD : G.IsNClique k D) {XD : Finset V}
    (hXD : ∀ x ∈ XD, x ∉ D ∧ ∃ Q : Finset V, G.IsNClique k Q ∧ x ∈ Q ∧ ∃ w ∈ Q, w ∈ D) :
    XD.card ≤ 2 := by
  by_contra hcon
  have h3 : 3 ≤ XD.card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
  have hT : ∀ x ∈ T, (D.filter (fun v => ¬ G.Adj v x)).card ≤ 2 := by
    intro x hx
    obtain ⟨hxD, Q, hQ, hxQ, w, hwQ, hwD⟩ := hXD x (hTsub hx)
    exact nonadj_le_two G hdeg hD hQ hwQ hwD hxQ hxD
  have hc := common_card G T hT
  have hDk : D.card = k := hD.card_eq
  have hpos : 0 < (D.filter (fun v => ∀ y ∈ T, G.Adj v y)).card := by omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  obtain ⟨hvD, hvT⟩ := mem_filter.mp hv
  have hsub : T ⊆ G.neighborFinset v \ D := by
    intro x hx
    exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr (hvT x hx), (hXD x (hTsub hx)).1⟩
  have h4 := card_le_card hsub
  have h5 := outside_le_two G hdeg hD hvD
  omega

/-- A vertex of `D` adjacent to all of `XD` lies in every `k`-clique meeting `D`. -/
theorem core_subset (hfree : G.CliqueFree (k + 1)) {D : Finset V} (hD : G.IsNClique k D)
    {XD : Finset V}
    (hXD : ∀ x, x ∉ D → (∃ Q : Finset V, G.IsNClique k Q ∧ x ∈ Q ∧ ∃ w ∈ Q, w ∈ D) → x ∈ XD)
    {Q : Finset V} (hQ : G.IsNClique k Q) {w : V} (hwQ : w ∈ Q) (hwD : w ∈ D) {v : V}
    (hvD : v ∈ D) (hvX : ∀ x ∈ XD, G.Adj v x) : v ∈ Q := by
  by_contra hvQ
  have hadj : ∀ u ∈ Q, G.Adj v u := by
    intro u hu
    by_cases huD : u ∈ D
    · exact hD.isClique (mem_coe.mpr hvD) (mem_coe.mpr huD) (fun h => hvQ (by rw [h]; exact hu))
    · exact hvX u (hXD u huD ⟨Q, hQ, hu, w, hwQ, hwD⟩)
  apply hfree (insert v Q)
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_insert.mp (mem_coe.mp ha) with h1 | h1
    · rcases mem_insert.mp (mem_coe.mp hb) with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1]
        exact hadj b h2
    · rcases mem_insert.mp (mem_coe.mp hb) with h2 | h2
      · rw [h2]
        exact (hadj a h1).symm
      · exact hQ.isClique (mem_coe.mpr h1) (mem_coe.mpr h2) hab
  · rw [card_insert_of_notMem hvQ, hQ.card_eq]

/-- The core has at least 8 vertices, or its vertices have all their neighbours in `D ∪ XD`. -/
theorem core_big_or_closed (hk : 9 ≤ k) (hdeg : ∀ v, G.degree v ≤ k + 1) {D : Finset V}
    (hD : G.IsNClique k D) {XD : Finset V}
    (hXD : ∀ x, x ∈ XD ↔ x ∉ D ∧ ∃ Q : Finset V, G.IsNClique k Q ∧ x ∈ Q ∧ ∃ w ∈ Q, w ∈ D) :
    8 ≤ (D.filter (fun v => ∀ y ∈ XD, G.Adj v y)).card ∨
      ((D.filter (fun v => ∀ y ∈ XD, G.Adj v y)).Nonempty ∧
        ∀ v ∈ D.filter (fun v => ∀ y ∈ XD, G.Adj v y), ∀ u, G.Adj v u → u ∈ D ∨ u ∈ XD) := by
  have hX2 : XD.card ≤ 2 := ext_le_two G (by omega) hdeg hD (fun x hx => (hXD x).mp hx)
  have hDk : D.card = k := hD.card_eq
  have hT : ∀ x ∈ XD, (D.filter (fun v => ¬ G.Adj v x)).card ≤ 2 := by
    intro x hx
    obtain ⟨hxD, Q, hQ, hxQ, w, hwQ, hwD⟩ := (hXD x).mp hx
    exact nonadj_le_two G hdeg hD hQ hwQ hwD hxQ hxD
  have hc := common_card G XD hT
  by_cases h2 : XD.card = 2
  · right
    have hpos : 0 < (D.filter (fun v => ∀ y ∈ XD, G.Adj v y)).card := by omega
    refine ⟨card_pos.mp hpos, ?_⟩
    intro v hv u hvu
    obtain ⟨hvD, hvX⟩ := mem_filter.mp hv
    by_contra hcon
    have huD : u ∉ D := fun h => hcon (Or.inl h)
    have huX : u ∉ XD := fun h => hcon (Or.inr h)
    have hsub : insert u XD ⊆ G.neighborFinset v \ D := by
      intro y hy
      rcases mem_insert.mp hy with h | h
      · rw [h]
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v u).mpr hvu, huD⟩
      · exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v y).mpr (hvX y h), ((hXD y).mp h).1⟩
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem huX] at h1
    have h3 := outside_le_two G hdeg hD hvD
    omega
  · left
    by_cases h1 : XD.card = 1
    · obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxX : x ∈ XD := by
        rw [hx]
        exact mem_singleton_self x
      obtain ⟨hxD, Q, hQ, hxQ, w, hwQ, hwD⟩ := (hXD x).mp hxX
      have hQD : (Q \ D).card ≤ 1 := by
        have hsub : Q \ D ⊆ XD := by
          intro u hu
          obtain ⟨huQ, huD⟩ := mem_sdiff.mp hu
          exact (hXD u).mpr ⟨huD, Q, hQ, huQ, w, hwQ, hwD⟩
        have h0 := card_le_card hsub
        omega
      have hQk : Q.card = k := hQ.card_eq
      have hsplit := card_sdiff_add_card_inter Q D
      have hsub2 : Q ∩ D ⊆ D.filter (fun v => ∀ y ∈ XD, G.Adj v y) := by
        intro v hv
        obtain ⟨hvQ, hvD⟩ := mem_inter.mp hv
        refine mem_filter.mpr ⟨hvD, ?_⟩
        intro y hy
        have hyx : y = x := by
          rw [hx] at hy
          exact mem_singleton.mp hy
        rw [hyx]
        exact hQ.isClique (mem_coe.mpr hvQ) (mem_coe.mpr hxQ)
          (fun h => hxD (by rw [← h]; exact hvD))
      have h0 := card_le_card hsub2
      omega
    · omega

/-- A vertex in a `k`-clique meeting `D` is in no `k`-clique disjoint from `D`. -/
theorem ext_not_mem (hk : 5 ≤ k) (hdeg : ∀ v, G.degree v ≤ k + 1) {D D' Q : Finset V}
    (hD : G.IsNClique k D) (hD' : G.IsNClique k D') (hdis : Disjoint D D')
    (hQ : G.IsNClique k Q) {w : V} (hwQ : w ∈ Q) (hwD : w ∈ D) {x : V} (hxQ : x ∈ Q) :
    x ∉ D' := by
  intro hxD'
  have h1 := inter_ge G hdeg hD hQ hwQ hwD
  have h2 := inter_ge G hdeg hD' hQ hxQ hxD'
  have hdis2 : Disjoint (Q ∩ D) (Q ∩ D') := by
    rw [disjoint_left]
    intro a ha ha'
    exact (disjoint_left.mp hdis) (mem_inter.mp ha).2 (mem_inter.mp ha').2
  have h3 : ((Q ∩ D) ∪ (Q ∩ D')).card ≤ Q.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  rw [card_union_of_disjoint hdis2] at h3
  have h4 : Q.card = k := hQ.card_eq
  omega

/-- The hitting lemma. -/
theorem hitting (k : ℕ) (hk : 9 ≤ k) : BK9.Bridge.Hitting k := by
  intro V _ _ G _ hdeg hfree
  classical
  -- a largest family of pairwise disjoint k-cliques
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Finset (Finset (Finset V)), ∀ F, F ∈ Fam ↔
      ((∀ D ∈ F, G.IsNClique k D) ∧ ∀ D ∈ F, ∀ D' ∈ F, D ≠ D' → Disjoint D D') :=
    ⟨univ.filter (fun F => (∀ D ∈ F, G.IsNClique k D) ∧
        ∀ D ∈ F, ∀ D' ∈ F, D ≠ D' → Disjoint D D'),
      fun F => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := Fam.exists_max_image Finset.card
    ⟨∅, (hFam ∅).mpr ⟨fun D hD => absurd hD (notMem_empty D),
      fun D hD => absurd hD (notMem_empty D)⟩⟩
  obtain ⟨hFK, hFdis⟩ := (hFam F).mp hFmem
  have hFmeet : ∀ Q, G.IsNClique k Q → ∃ D, D ∈ F ∧ ∃ w, w ∈ Q ∧ w ∈ D := by
    intro Q hQ
    by_contra hcon
    have hcon' : ∀ D ∈ F, ∀ w ∈ Q, w ∉ D := fun D hD w hw hwD => hcon ⟨D, hD, w, hw, hwD⟩
    have hQpos : 0 < Q.card := by
      rw [hQ.card_eq]
      omega
    obtain ⟨w0, hw0⟩ := card_pos.mp hQpos
    have hQF : Q ∉ F := fun h => hcon' Q h w0 hw0 hw0
    have hins : insert Q F ∈ Fam := by
      refine (hFam _).mpr ⟨?_, ?_⟩
      · intro D hD
        rcases mem_insert.mp hD with h | h
        · rw [h]
          exact hQ
        · exact hFK D h
      · intro D hD D' hD' hne
        rcases mem_insert.mp hD with h | h
        · rcases mem_insert.mp hD' with h' | h'
          · exact absurd (h.trans h'.symm) hne
          · rw [h, disjoint_left]
            intro a ha ha'
            exact hcon' D' h' a ha ha'
        · rcases mem_insert.mp hD' with h' | h'
          · rw [h', disjoint_right]
            intro a ha ha'
            exact hcon' D h a ha ha'
          · exact hFdis D h D' h' hne
    have hle := hFmax _ hins
    rw [card_insert_of_notMem hQF] at hle
    omega
  -- outside vertices and cores
  obtain ⟨X, hX⟩ : ∃ X : Finset V → Finset V, ∀ D x, x ∈ X D ↔
      (x ∉ D ∧ ∃ Q : Finset V, G.IsNClique k Q ∧ x ∈ Q ∧ ∃ w ∈ Q, w ∈ D) :=
    ⟨fun D => univ.filter (fun x => x ∉ D ∧ ∃ Q : Finset V, G.IsNClique k Q ∧ x ∈ Q ∧
        ∃ w ∈ Q, w ∈ D),
      fun D x => ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset V → Finset V,
      ∀ D, A D = D.filter (fun v => ∀ y ∈ X D, G.Adj v y) :=
    ⟨fun D => D.filter (fun v => ∀ y ∈ X D, G.Adj v y), fun D => rfl⟩
  have hAD : ∀ D, A D ⊆ D := by
    intro D
    rw [hA D]
    exact filter_subset _ _
  have hAX : ∀ D, ∀ v ∈ A D, ∀ x ∈ X D, G.Adj v x := by
    intro D v hv
    rw [hA D] at hv
    exact (mem_filter.mp hv).2
  have hAQ : ∀ D ∈ F, ∀ Q, G.IsNClique k Q → ∀ w, w ∈ Q → w ∈ D → A D ⊆ Q := by
    intro D hD Q hQ w hwQ hwD v hv
    exact core_subset G hfree (hFK D hD) (fun x hxD hex => (hX D x).mpr ⟨hxD, hex⟩) hQ hwQ hwD
      (hAD D hv) (hAX D v hv)
  have hcore : ∀ D ∈ F, 8 ≤ (A D).card ∨
      ((A D).Nonempty ∧ ∀ v ∈ A D, ∀ u, G.Adj v u → u ∈ D ∨ u ∈ X D) := by
    intro D hD
    rw [hA D]
    exact core_big_or_closed G hk hdeg (hFK D hD) (hX D)
  -- the member of F containing a vertex
  obtain ⟨part, hpart⟩ : ∃ part : V → Finset V, ∀ D ∈ F, ∀ v ∈ D, part v = D := by
    refine ⟨fun v => if h : ∃ D, D ∈ F ∧ v ∈ D then Classical.choose h else ∅, ?_⟩
    intro D hD v hv
    have h : ∃ D, D ∈ F ∧ v ∈ D := ⟨D, hD, hv⟩
    have hs := Classical.choose_spec h
    have he : (if h : ∃ D, D ∈ F ∧ v ∈ D then Classical.choose h else (∅ : Finset V)) =
        Classical.choose h := dif_pos h
    show (if h : ∃ D, D ∈ F ∧ v ∈ D then Classical.choose h else (∅ : Finset V)) = D
    rw [he]
    by_contra hne
    exact (disjoint_left.mp (hFdis _ hs.1 D hD hne)) hs.2 hv
  -- big cores
  obtain ⟨Fb, hFb⟩ : ∃ Fb : Finset (Finset V), ∀ D, D ∈ Fb ↔ D ∈ F ∧ 8 ≤ (A D).card :=
    ⟨F.filter (fun D => 8 ≤ (A D).card), fun D => mem_filter⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset V, ∀ v, v ∈ S ↔ ∃ D, D ∈ Fb ∧ v ∈ A D :=
    ⟨Fb.biUnion A, fun v => mem_biUnion⟩
  have hSpart : ∀ v ∈ S, part v ∈ F ∧ v ∈ part v := by
    intro v hv
    obtain ⟨D, hDb, hvA⟩ := (hS v).mp hv
    have hDF := ((hFb D).mp hDb).1
    rw [hpart D hDF v (hAD D hvA)]
    exact ⟨hDF, hAD D hvA⟩
  obtain ⟨f, hf, hfind⟩ := BK9.Transversal.independent_transversal
    (fun u v => G.Adj u v ∧ part u ≠ part v ∧ u ∈ S ∧ v ∈ S)
    (fun u v h => ⟨h.1.symm, fun e => h.2.1 e.symm, h.2.2.2, h.2.2.1⟩)
    (fun u h => h.2.1 rfl)
    (by
      intro u T hT
      by_cases hTne : T.Nonempty
      · obtain ⟨v0, hv0⟩ := hTne
        obtain ⟨hpF, hup⟩ := hSpart u (hT v0 hv0).2.2.1
        refine le_trans (card_le_card ?_) (outside_le_two G hdeg (hFK _ hpF) hup)
        intro v hv
        have hR := hT v hv
        refine mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr hR.1, fun hvD => hR.2.1 ?_⟩
        exact (hpart _ hpF v hvD).symm
      · rw [not_nonempty_iff_eq_empty.mp hTne]
        simp)
    part S Fb
    (by
      intro D hDb
      obtain ⟨hDF, h8⟩ := (hFb D).mp hDb
      refine le_trans h8 (card_le_card ?_)
      intro v hv
      exact mem_filter.mpr ⟨(hS v).mpr ⟨D, hDb, hv⟩, hpart D hDF v (hAD D hv)⟩)
  have hfA : ∀ i : {D // D ∈ Fb}, f i ∈ A i.1 := by
    intro i
    obtain ⟨D, hDb, hvA⟩ := (hS _).mp (hf i).1
    have hDF := ((hFb D).mp hDb).1
    have e1 : part (f i) = D := hpart D hDF _ (hAD D hvA)
    have e2 : D = i.1 := e1.symm.trans (hf i).2
    rw [← e2]
    exact hvA
  -- small cores
  have hgex : ∀ i : {D // D ∈ F ∧ ¬ 8 ≤ (A D).card},
      ∃ v, v ∈ A i.1 ∧ ∀ u, G.Adj v u → u ∈ i.1 ∨ u ∈ X i.1 := by
    intro i
    rcases hcore i.1 i.2.1 with h | ⟨⟨v, hv⟩, hcl⟩
    · exact absurd h i.2.2
    · exact ⟨v, hv, hcl v hv⟩
  choose g hg using hgex
  obtain ⟨rep, hrepb, hreps⟩ : ∃ rep : {D // D ∈ F} → V,
      (∀ (i : {D // D ∈ F}) (h : 8 ≤ (A i.1).card), rep i = f ⟨i.1, (hFb i.1).mpr ⟨i.2, h⟩⟩) ∧
      (∀ (i : {D // D ∈ F}) (h : ¬ 8 ≤ (A i.1).card), rep i = g ⟨i.1, ⟨i.2, h⟩⟩) :=
    ⟨fun i => if h : 8 ≤ (A i.1).card then f ⟨i.1, (hFb i.1).mpr ⟨i.2, h⟩⟩
        else g ⟨i.1, ⟨i.2, h⟩⟩,
      fun i h => dif_pos h, fun i h => dif_neg h⟩
  have hrepA : ∀ i : {D // D ∈ F}, rep i ∈ A i.1 := by
    intro i
    by_cases h : 8 ≤ (A i.1).card
    · rw [hrepb i h]
      exact hfA ⟨i.1, (hFb i.1).mpr ⟨i.2, h⟩⟩
    · rw [hreps i h]
      exact (hg ⟨i.1, ⟨i.2, h⟩⟩).1
  -- a small core has no neighbour in another member of F
  have hsmall : ∀ i j : {D // D ∈ F}, i.1 ≠ j.1 → ¬ 8 ≤ (A i.1).card →
      ¬ G.Adj (rep i) (rep j) := by
    intro i j hne h hadj
    rw [hreps i h] at hadj
    have hjD : rep j ∈ j.1 := hAD j.1 (hrepA j)
    have hdis : Disjoint i.1 j.1 := hFdis i.1 i.2 j.1 j.2 hne
    rcases (hg ⟨i.1, ⟨i.2, h⟩⟩).2 _ hadj with h1 | h1
    · exact (disjoint_left.mp hdis) h1 hjD
    · obtain ⟨-, Q, hQ, hxQ, w, hwQ, hwD⟩ := (hX i.1 _).mp h1
      exact ext_not_mem G (by omega) hdeg (hFK i.1 i.2) (hFK j.1 j.2) hdis hQ hwQ hwD hxQ hjD
  refine ⟨univ.image rep, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    by_cases hij : i.1 = j.1
    · have hij' : i = j := Subtype.ext hij
      rw [hij'] at hab
      exact G.ne_of_adj hab rfl
    · by_cases hi8 : 8 ≤ (A i.1).card
      · by_cases hj8 : 8 ≤ (A j.1).card
        · rw [hrepb i hi8, hrepb j hj8] at hab
          have hDi := (hFb i.1).mpr ⟨i.2, hi8⟩
          have hDj := (hFb j.1).mpr ⟨j.2, hj8⟩
          have hSi := (hf ⟨i.1, hDi⟩).1
          have hSj := (hf ⟨j.1, hDj⟩).1
          refine hfind ⟨i.1, hDi⟩ ⟨j.1, hDj⟩ ⟨hab, ?_, hSi, hSj⟩
          rw [(hf ⟨i.1, hDi⟩).2, (hf ⟨j.1, hDj⟩).2]
          exact hij
        · exact hsmall j i (fun e => hij e.symm) hj8 hab.symm
      · exact hsmall i j hij hi8 hab
  · intro Q hQ
    obtain ⟨D, hDF, w, hwQ, hwD⟩ := hFmeet Q hQ
    exact ⟨rep ⟨D, hDF⟩, hAQ D hDF Q hQ w hwQ hwD (hrepA ⟨D, hDF⟩),
      mem_image.mpr ⟨⟨D, hDF⟩, mem_univ _, rfl⟩⟩

end BK9.Hit

namespace BK9.Bridge

/-- The statement at maximum degree nine gives the statement at every maximum degree at least
nine.  No hypothesis beyond the case nine. -/
theorem all_of_nine (h9 : BKat 9) : ∀ k, 9 ≤ k → BKat k :=
  bridge h9 (fun k hk => BK9.Hit.hitting k hk)

end BK9.Bridge
