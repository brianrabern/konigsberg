import Seven
import Seven.Hall

/-!
# Eight-cliques in a minimum counterexample: first steps

Built on the external minimum-order package (`proofs/k7-minimum` in bkdb): `BK9.Reverse.Minimum`,
`BK9.ChildMinimal.colOn_of_le` (a proper induced subgraph with edges added is 8-colourable if its
degrees stay at most nine and it has no 9-clique), and on `Hall.lean` (`BK9.Attach`).

* `no_three_over_seven`: no three vertices are joined to the same 7-clique.  (For `k = 9` this is
  the contraction step of Cranston and Rabern, *Conjectures equivalent to the Borodin–Kostochka
  conjecture that appear weaker*, Lemma 2.5; here it is done by adding edges.)
* `two_low`: if two vertices of an 8-clique `Q` have exactly one neighbour outside `Q` each, and these
  two outside neighbours are different, then they are non-adjacent and joined to a common 7-clique
  disjoint from `Q`.
-/

open Finset

namespace BK9.Reverse.Eight

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex of an 8-clique has at most two neighbours outside it. -/
theorem out_card_le (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q : V}
    (hq : q ∈ Q) : (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 2 := by
  have hsub : Q.erase q ∪ (univ.filter fun x => x ∉ Q ∧ G.Adj q x) ⊆ G.neighborFinset q := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp hx with h | h
    · exact hQ.1 (mem_coe.mpr hq) (mem_coe.mpr (mem_erase.mp h).2)
        (fun e => (mem_erase.mp h).1 e.symm)
    · exact (mem_filter.mp h).2.2
  have hdisj : Disjoint (Q.erase q) (univ.filter fun x => x ∉ Q ∧ G.Adj q x) := by
    rw [disjoint_left]
    intro x hx hx'
    exact (mem_filter.mp hx').2.1 (mem_erase.mp hx).2
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hq, hQ.2,
    SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := hdeg q
  omega

/-- A colouring with natural numbers below 8 as a colouring with `Fin 8`. -/
theorem fin_of_colOn {G' : SimpleGraph V} {R : Finset V} (h : ColOn G' R 8) :
    ∃ φ : V → Fin 8, ∀ u ∈ R, ∀ v ∈ R, G'.Adj u v → φ u ≠ φ v := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨fun v => if h : c v < 8 then ⟨c v, h⟩ else 0, fun u hu v hv huv heq => ?_⟩
  have e1 : (if h : c u < 8 then (⟨c u, h⟩ : Fin 8) else 0) = ⟨c u, hc u hu⟩ := dif_pos (hc u hu)
  have e2 : (if h : c v < 8 then (⟨c v, h⟩ : Fin 8) else 0) = ⟨c v, hc v hv⟩ := dif_pos (hc v hv)
  have heq' : (⟨c u, hc u hu⟩ : Fin 8) = ⟨c v, hc v hv⟩ := by
    rw [← e1, ← e2]
    exact heq
  exact hp u hu v hv huv (congrArg Fin.val heq')

/-- Degree in a set `R` after edges are added: a vertex that gains at most one neighbour `z` and has
a neighbour `q` outside `R`. -/
theorem degIn_gain_one (hdeg : ∀ v, G.degree v ≤ 9) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {R : Finset V} {v z q : V} (hvq : G.Adj v q) (hq : q ∉ R)
    (hall : ∀ u, G'.Adj v u → G.Adj v u ∨ u = z) : degIn G' R v ≤ 9 := by
  have hsub : anchors G' R v ⊆ insert z ((G.neighborFinset v).erase q) := by
    intro u hu
    obtain ⟨huR, hvu⟩ := mem_anchors.mp hu
    rcases hall u hvu with h | h
    · refine mem_insert_of_mem (mem_erase.mpr ⟨fun e => ?_, ?_⟩)
      · rw [e] at huR
        exact hq huR
      · rw [SimpleGraph.mem_neighborFinset]
        exact h
    · rw [h]
      exact mem_insert_self _ _
  have h1 := card_le_card hsub
  have h2 := card_insert_le z ((G.neighborFinset v).erase q)
  have hmem : q ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact hvq
  have h3 := card_erase_of_mem hmem
  have h4 := hdeg v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h4
  show (anchors G' R v).card ≤ 9
  omega

/-- Degree in a set `R` after edges are added: a vertex that gains no neighbour. -/
theorem degIn_gain_none (hdeg : ∀ v, G.degree v ≤ 9) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {R : Finset V} {v : V} (hall : ∀ u, G'.Adj v u → G.Adj v u) : degIn G' R v ≤ 9 := by
  have hsub : anchors G' R v ⊆ G.neighborFinset v := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    exact hall u (mem_anchors.mp hu).2
  have h1 := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  show (anchors G' R v).card ≤ 9
  exact h1.trans (hdeg v)

/-- Neighbours outside a 7-clique of a vertex joined to it: at most two. -/
theorem card_nbrs_off_le (hdeg : ∀ v, G.degree v ≤ 9) {W : Finset V} (hW : G.IsNClique 7 W) {p : V}
    (hp : ∀ w ∈ W, G.Adj p w) : (G.neighborFinset p \ W).card ≤ 2 := by
  have hsub : W ⊆ G.neighborFinset p := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hp w hw
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := hdeg p
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
  have h3 := hW.2
  omega

/-- **No three vertices over a 7-clique.**  In a minimum-order counterexample there are no three
distinct vertices each adjacent to every vertex of the same 7-clique. -/
theorem no_three_over_seven (g : Minimum G) {W : Finset V} (hW : G.IsNClique 7 W) {x₁ x₂ y : V}
    (h12 : x₁ ≠ x₂) (h1y : x₁ ≠ y) (h2y : x₂ ≠ y)
    (a1 : ∀ w ∈ W, G.Adj x₁ w) (a2 : ∀ w ∈ W, G.Adj x₂ w) (ay : ∀ w ∈ W, G.Adj y w) : False := by
  have n1 : x₁ ∉ W := fun h => G.ne_of_adj (a1 x₁ h) rfl
  have n2 : x₂ ∉ W := fun h => G.ne_of_adj (a2 x₂ h) rfl
  have ny : y ∉ W := fun h => G.ne_of_adj (ay y h) rfl
  -- two vertices joined to `W` are not adjacent
  have nadj : ∀ {p r : V}, (∀ w ∈ W, G.Adj p w) → (∀ w ∈ W, G.Adj r w) → ¬ G.Adj p r := by
    intro p r hp hr hpr
    exact g.cliqueFree _ ((hW.insert hr).insert (fun b hb => by
      rcases mem_insert.mp hb with h | h
      · rw [h]
        exact hpr
      · exact hp b h))
  -- a vertex of `W` has no neighbour besides `W`, `x₁`, `x₂`, `y`
  have hWn : ∀ w ∈ W, ∀ u, G.Adj w u → u ∈ W ∨ u = x₁ ∨ u = x₂ ∨ u = y := by
    intro w hw u hwu
    have hsub : insert x₁ (insert x₂ (insert y (W.erase w))) ⊆ G.neighborFinset w := by
      intro t ht
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_insert.mp ht with h | ht
      · rw [h]
        exact (a1 w hw).symm
      rcases mem_insert.mp ht with h | ht
      · rw [h]
        exact (a2 w hw).symm
      rcases mem_insert.mp ht with h | ht
      · rw [h]
        exact (ay w hw).symm
      · exact hW.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp ht).2)
          (fun e => (mem_erase.mp ht).1 e.symm)
    have c1 : (insert y (W.erase w)).card = (W.erase w).card + 1 :=
      card_insert_of_notMem (fun h => ny (mem_erase.mp h).2)
    have c2 : (insert x₂ (insert y (W.erase w))).card = (insert y (W.erase w)).card + 1 :=
      card_insert_of_notMem (fun h => by
        rcases mem_insert.mp h with h | h
        · exact h2y h
        · exact n2 (mem_erase.mp h).2)
    have c3 : (insert x₁ (insert x₂ (insert y (W.erase w)))).card =
        (insert x₂ (insert y (W.erase w))).card + 1 :=
      card_insert_of_notMem (fun h => by
        rcases mem_insert.mp h with h | h
        · exact h12 h
        rcases mem_insert.mp h with h | h
        · exact h1y h
        · exact n1 (mem_erase.mp h).2)
    have c4 := card_erase_of_mem hw
    have c5 := hW.2
    have c6 := g.degree_le w
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at c6
    have heq := eq_of_subset_of_card_le hsub (by omega)
    have hu : u ∈ G.neighborFinset w := by
      rw [SimpleGraph.mem_neighborFinset]
      exact hwu
    rw [← heq] at hu
    rcases mem_insert.mp hu with h | hu
    · exact Or.inr (Or.inl h)
    rcases mem_insert.mp hu with h | hu
    · exact Or.inr (Or.inr (Or.inl h))
    rcases mem_insert.mp hu with h | hu
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (mem_erase.mp hu).2
  -- the graph with `y` joined to the outside neighbours of `x₁` and `x₂`
  obtain ⟨G', hadj⟩ : ∃ G' : SimpleGraph V, ∀ a b, G'.Adj a b ↔
      G.Adj a b ∨ (a ≠ b ∧
        ((a = y ∧ (b ∉ W ∧ (G.Adj x₁ b ∨ G.Adj x₂ b))) ∨
         (b = y ∧ (a ∉ W ∧ (G.Adj x₁ a ∨ G.Adj x₂ a))))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun a b => a = y ∧ (b ∉ W ∧ (G.Adj x₁ b ∨ G.Adj x₂ b))),
      fun a b => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  haveI : DecidableRel G'.Adj := Classical.decRel _
  have hle : ∀ u v, G.Adj u v → G'.Adj u v := fun u v h => (hadj u v).mpr (Or.inl h)
  have hRdef : ∀ v, v ∈ univ \ insert x₁ (insert x₂ W) ↔ v ≠ x₁ ∧ v ≠ x₂ ∧ v ∉ W := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
  generalize hR : univ \ insert x₁ (insert x₂ W) = R at hRdef
  have hRne : R ≠ univ := by
    intro h
    have : x₁ ∈ R := by rw [h]; exact mem_univ _
    exact ((hRdef x₁).mp this).1 rfl
  have hyR : y ∈ R := (hRdef y).mpr ⟨fun e => h1y e.symm, fun e => h2y e.symm, ny⟩
  -- `y` has few neighbours in the new graph
  have hy6 : degIn G' R y ≤ 6 := by
    have hsub : anchors G' R y ⊆
        (G.neighborFinset y \ W) ∪ ((G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W)) := by
      intro u hu
      obtain ⟨huR, hyu⟩ := mem_anchors.mp hu
      have huW : u ∉ W := ((hRdef u).mp huR).2.2
      have hP : ∀ t, t ∉ W → (G.Adj x₁ t ∨ G.Adj x₂ t) →
          t ∈ (G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W) := by
        intro t htW ht
        rcases ht with h | h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h, htW⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h, htW⟩)
      rcases (hadj y u).mp hyu with h | ⟨-, ⟨-, h1, h2⟩ | ⟨h0, h1, h2⟩⟩
      · exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h, huW⟩)
      · exact mem_union_right _ (hP u h1 h2)
      · rw [h0]
        exact mem_union_right _ (hP y h1 h2)
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset y \ W)
      ((G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W))
    have h3 := card_union_le (G.neighborFinset x₁ \ W) (G.neighborFinset x₂ \ W)
    have h4 := card_nbrs_off_le g.degree_le hW ay
    have h5 := card_nbrs_off_le g.degree_le hW a1
    have h6 := card_nbrs_off_le g.degree_le hW a2
    show (anchors G' R y).card ≤ 6
    omega
  have hdeg' : ∀ v ∈ R, degIn G' R v ≤ 9 := by
    intro v hv
    by_cases hvy : v = y
    · rw [hvy]
      omega
    · by_cases hv1 : G.Adj x₁ v
      · exact degIn_gain_one g.degree_le G' (z := y) hv1.symm
          (fun h => ((hRdef x₁).mp h).1 rfl) (fun u hu => by
            rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
            · exact Or.inl h
            · exact absurd h hvy
            · exact Or.inr h)
      · by_cases hv2 : G.Adj x₂ v
        · exact degIn_gain_one g.degree_le G' (z := y) hv2.symm
            (fun h => ((hRdef x₂).mp h).2.1 rfl) (fun u hu => by
              rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
              · exact Or.inl h
              · exact absurd h hvy
              · exact Or.inr h)
        · exact degIn_gain_none g.degree_le G' (fun u hu => by
            rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨-, -, h⟩⟩
            · exact h
            · exact absurd h hvy
            · rcases h with h | h
              · exact absurd h hv1
              · exact absurd h hv2)
  have hK' : ∀ K ⊆ R, ¬ G'.IsNClique 9 K := by
    intro K hKR hK
    by_cases hyK : y ∈ K
    · have hsub : K.erase y ⊆ anchors G' R y := by
        intro u hu
        have hu' := mem_erase.mp hu
        exact mem_anchors.mpr ⟨hKR hu'.2,
          hK.1 (mem_coe.mpr hyK) (mem_coe.mpr hu'.2) (fun e => hu'.1 e.symm)⟩
      have h1 := card_le_card hsub
      have h2 := card_erase_of_mem hyK
      have h3 := hK.2
      have h4 : (anchors G' R y).card ≤ 6 := hy6
      omega
    · apply g.cliqueFree K
      refine ⟨fun a ha b hb hab => ?_, hK.2⟩
      rcases (hadj a b).mp (hK.1 ha hb hab) with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd (h ▸ mem_coe.mp ha) hyK
      · exact absurd (h ▸ mem_coe.mp hb) hyK
  obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn_of_le G' hle hRne hdeg' hK')
  -- colour `x₁` and `x₂` like `y`
  have hψ : ∀ u v, u ∉ W → v ∉ W → G.Adj u v →
      (if u = x₁ ∨ u = x₂ then φ y else φ u) ≠ (if v = x₁ ∨ v = x₂ then φ y else φ v) := by
    have one : ∀ u v, (u = x₁ ∨ u = x₂) → ¬ (v = x₁ ∨ v = x₂) → v ∉ W → G.Adj u v → φ y ≠ φ v := by
      intro u v hu hv hvW huv
      push Not at hv
      have hvR : v ∈ R := (hRdef v).mpr ⟨hv.1, hv.2, hvW⟩
      have hxv : G.Adj x₁ v ∨ G.Adj x₂ v := by
        rcases hu with h | h
        · exact Or.inl (h ▸ huv)
        · exact Or.inr (h ▸ huv)
      have hvy : v ≠ y := by
        intro e
        rw [e] at hxv
        rcases hxv with h | h
        · exact nadj a1 ay h
        · exact nadj a2 ay h
      exact hφ y hyR v hvR ((hadj y v).mpr (Or.inr ⟨fun e => hvy e.symm, Or.inl ⟨rfl, hvW, hxv⟩⟩))
    intro u v huW hvW huv
    by_cases hu : u = x₁ ∨ u = x₂
    · by_cases hv : v = x₁ ∨ v = x₂
      · exfalso
        rcases hu with h | h <;> rcases hv with h' | h'
        · rw [h, h'] at huv
          exact G.ne_of_adj huv rfl
        · rw [h, h'] at huv
          exact nadj a1 a2 huv
        · rw [h, h'] at huv
          exact nadj a2 a1 huv
        · rw [h, h'] at huv
          exact G.ne_of_adj huv rfl
      · rw [if_pos hu, if_neg hv]
        exact one u v hu hv hvW huv
    · by_cases hv : v = x₁ ∨ v = x₂
      · rw [if_neg hu, if_pos hv]
        exact fun e => one v u hv hu huW huv.symm e.symm
      · rw [if_neg hu, if_neg hv]
        push Not at hu hv
        exact hφ u ((hRdef u).mpr ⟨hu.1, hu.2, huW⟩) v ((hRdef v).mpr ⟨hv.1, hv.2, hvW⟩)
          (hle u v huv)
  obtain ⟨S, hSW, hlt⟩ := Attach.exists_hall_violator W
    (fun v => if v = x₁ ∨ v = x₂ then φ y else φ v) hψ g.not_colorable
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  obtain ⟨q0, hq0⟩ := hSpos
  -- every vertex of `W` sees only the colour of `y`
  have hseen : Attach.seen G W (fun v => if v = x₁ ∨ v = x₂ then φ y else φ v) q0 ⊆ {φ y} := by
    intro c hc
    obtain ⟨x, hxW, hqx, hcx⟩ := Attach.mem_seen.mp hc
    have hcx' : (if x = x₁ ∨ x = x₂ then φ y else φ x) = c := hcx
    rw [mem_singleton, ← hcx']
    rcases hWn q0 (hSW hq0) x hqx with h | h | h | h
    · exact absurd h hxW
    · exact if_pos (Or.inl h)
    · exact if_pos (Or.inr h)
    · by_cases hx : x = x₁ ∨ x = x₂
      · exact if_pos hx
      · rw [if_neg hx, h]
  have h1 : ({φ y} : Finset (Fin 8))ᶜ ⊆
      S.biUnion fun q => (Attach.seen G W (fun v => if v = x₁ ∨ v = x₂ then φ y else φ v) q)ᶜ :=
    (compl_subset_compl.mpr hseen).trans
      (subset_biUnion_of_mem
        (fun q => (Attach.seen G W (fun v => if v = x₁ ∨ v = x₂ then φ y else φ v) q)ᶜ) hq0)
  have h2 := card_le_card h1
  rw [card_compl, Fintype.card_fin, card_singleton] at h2
  have h3 := card_le_card hSW
  have h4 := hW.2
  omega

/-- **Two low vertices of an 8-clique.**  Let `Q` be an 8-clique of a minimum-order counterexample and
let `q₁`, `q₂` in `Q` have exactly one neighbour outside `Q` each, `x₁` and `x₂`, with `x₁ ≠ x₂`.  Then
`x₁` and `x₂` are not adjacent and are both joined to a 7-clique disjoint from `Q`. -/
theorem two_low (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q₁ q₂ x₁ x₂ : V}
    (h₁ : q₁ ∈ Q) (h₂ : q₂ ∈ Q)
    (o₁ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₁ x) = {x₁})
    (o₂ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₂ x) = {x₂}) (hx : x₁ ≠ x₂) :
    ¬ G.Adj x₁ x₂ ∧ ∃ W : Finset V, G.IsNClique 7 W ∧ Disjoint W Q ∧
      ∀ w ∈ W, G.Adj x₁ w ∧ G.Adj x₂ w := by
  have hx1 : x₁ ∉ Q ∧ G.Adj q₁ x₁ := by
    have h : x₁ ∈ (univ.filter fun x => x ∉ Q ∧ G.Adj q₁ x) := by
      rw [o₁]
      exact mem_singleton_self _
    exact (mem_filter.mp h).2
  have hx2 : x₂ ∉ Q ∧ G.Adj q₂ x₂ := by
    have h : x₂ ∈ (univ.filter fun x => x ∉ Q ∧ G.Adj q₂ x) := by
      rw [o₂]
      exact mem_singleton_self _
    exact (mem_filter.mp h).2
  have hq12 : q₁ ≠ q₂ := by
    intro e
    rw [e] at o₁
    rw [o₁] at o₂
    exact hx (singleton_inj.mp o₂)
  obtain ⟨G', hadj⟩ : ∃ G' : SimpleGraph V, ∀ a b, G'.Adj a b ↔
      G.Adj a b ∨ (a ≠ b ∧ ((a = x₁ ∧ b = x₂) ∨ (b = x₁ ∧ a = x₂))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun a b => a = x₁ ∧ b = x₂),
      fun a b => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  haveI : DecidableRel G'.Adj := Classical.decRel _
  have hle : ∀ u v, G.Adj u v → G'.Adj u v := fun u v h => (hadj u v).mpr (Or.inl h)
  have hRne : univ \ Q ≠ univ := by
    intro h
    have : q₁ ∈ univ \ Q := by rw [h]; exact mem_univ _
    exact (mem_sdiff.mp this).2 h₁
  have hxR1 : x₁ ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _, hx1.1⟩
  have hxR2 : x₂ ∈ univ \ Q := mem_sdiff.mpr ⟨mem_univ _, hx2.1⟩
  -- with the edge `x₁x₂` the rest cannot be coloured
  have hno : ¬ ColOn G' (univ \ Q) 8 := by
    intro hcol
    obtain ⟨φ, hφ⟩ := fin_of_colOn hcol
    have hφG : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v := fun u v hu hv huv =>
      hφ u (mem_sdiff.mpr ⟨mem_univ _, hu⟩) v (mem_sdiff.mpr ⟨mem_univ _, hv⟩) (hle u v huv)
    have hne : φ x₁ ≠ φ x₂ :=
      hφ x₁ hxR1 x₂ hxR2 ((hadj x₁ x₂).mpr (Or.inr ⟨hx, Or.inl ⟨rfl, rfl⟩⟩))
    have hs1 : Attach.seen G Q φ q₁ = {φ x₁} := by
      unfold Attach.seen
      rw [o₁, image_singleton]
    have hs2 : Attach.seen G Q φ q₂ = {φ x₂} := by
      unfold Attach.seen
      rw [o₂, image_singleton]
    rcases Attach.k8_alternative Q hQ.2 (fun q hq => out_card_le g.degree_le hQ hq) φ hφG
      g.not_colorable with ⟨a, ha⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
    · have a1 := ha q₁ h₁
      have a2 := ha q₂ h₂
      rw [hs1, mem_singleton] at a1
      rw [hs2, mem_singleton] at a2
      exact hne (a1.symm.trans a2)
    · have hin : q₁ ∈ S ∨ q₂ ∈ S := by
        by_contra hcon
        push Not at hcon
        have hsub : S ⊆ (Q.erase q₁).erase q₂ := fun s hs =>
          mem_erase.mpr ⟨fun e => hcon.2 (e ▸ hs),
            mem_erase.mpr ⟨fun e => hcon.1 (e ▸ hs), hS hs⟩⟩
        have hc := card_le_card hsub
        have e1 := card_erase_of_mem (mem_erase.mpr ⟨hq12.symm, h₂⟩ : q₂ ∈ Q.erase q₁)
        have e2 := card_erase_of_mem h₁
        have e3 := hQ.2
        omega
      rcases hin with h | h
      · have h5 := congrArg card (hSC q₁ h)
        rw [hs1, card_singleton, hC] at h5
        omega
      · have h5 := congrArg card (hSC q₂ h)
        rw [hs2, card_singleton, hC] at h5
        omega
  have hdeg' : ∀ v ∈ univ \ Q, degIn G' (univ \ Q) v ≤ 9 := by
    intro v hv
    by_cases hv1 : v = x₁
    · rw [hv1]
      exact degIn_gain_one g.degree_le G' (z := x₂) hx1.2.symm
        (fun h => (mem_sdiff.mp h).2 h₁) (fun u hu => by
          rcases (hadj x₁ u).mp hu with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hx)
    · by_cases hv2 : v = x₂
      · rw [hv2]
        exact degIn_gain_one g.degree_le G' (z := x₁) hx2.2.symm
          (fun h => (mem_sdiff.mp h).2 h₂) (fun u hu => by
            rcases (hadj x₂ u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
            · exact Or.inl h
            · exact absurd h.symm hx
            · exact Or.inr h)
      · exact degIn_gain_none g.degree_le G' (fun u hu => by
          rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
          · exact h
          · exact absurd h hv1
          · exact absurd h hv2)
  have hK : ∃ K ⊆ univ \ Q, G'.IsNClique 9 K := by
    by_contra hcon
    push Not at hcon
    exact hno (g.childMinimal.colOn_of_le G' hle hRne hdeg' hcon)
  obtain ⟨K, hKR, hKc⟩ := hK
  have hpair : x₁ ∈ K ∧ x₂ ∈ K ∧ ¬ G.Adj x₁ x₂ := by
    by_contra hcon
    apply g.cliqueFree K
    refine ⟨fun a ha b hb hab => ?_, hKc.2⟩
    rcases (hadj a b).mp (hKc.1 ha hb hab) with h | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · exact h
    · by_contra hna
      exact hcon ⟨e1 ▸ mem_coe.mp ha, e2 ▸ mem_coe.mp hb, fun hh => hna (by
        rw [e1, e2]
        exact hh)⟩
    · by_contra hna
      exact hcon ⟨e1 ▸ mem_coe.mp hb, e2 ▸ mem_coe.mp ha, fun hh => hna (by
        rw [e1, e2]
        exact hh.symm)⟩
  obtain ⟨hk1, hk2, hnadj⟩ := hpair
  refine ⟨hnadj, (K.erase x₁).erase x₂, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' := mem_erase.mp (mem_coe.mp ha)
    have hb' := mem_erase.mp (mem_coe.mp hb)
    have ha'' := mem_erase.mp ha'.2
    have hb'' := mem_erase.mp hb'.2
    rcases (hadj a b).mp (hKc.1 (mem_coe.mpr ha''.2) (mem_coe.mpr hb''.2) hab) with
      h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h
    · exact absurd h ha''.1
    · exact absurd h hb''.1
  · have e1 := card_erase_of_mem (mem_erase.mpr ⟨hx.symm, hk2⟩ : x₂ ∈ K.erase x₁)
    have e2 := card_erase_of_mem hk1
    have e3 := hKc.2
    omega
  · rw [disjoint_left]
    intro w hw hwQ
    exact (mem_sdiff.mp (hKR (mem_erase.mp (mem_erase.mp hw).2).2)).2 hwQ
  · intro w hw
    have hw1 := mem_erase.mp hw
    have hw2 := mem_erase.mp hw1.2
    constructor
    · rcases (hadj x₁ w).mp (hKc.1 (mem_coe.mpr hk1) (mem_coe.mpr hw2.2)
        (fun e => hw2.1 e.symm)) with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd h hw1.1
      · exact absurd h hw2.1
    · rcases (hadj x₂ w).mp (hKc.1 (mem_coe.mpr hk2) (mem_coe.mpr hw2.2)
        (fun e => hw1.1 e.symm)) with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd h hw1.1
      · exact absurd h hw2.1

/-! ### No two vertices over a 7-clique

Cranston and Rabern, Lemmas 2.3–2.5 at `k = 9`, in the form: a minimum-order counterexample has no
7-clique with two further vertices joined to all of it. -/

/-- Two vertices joined to a 7-clique are not adjacent. -/
theorem not_adj_of_joined (g : Minimum G) {W : Finset V} (hW : G.IsNClique 7 W) {p r : V}
    (hp : ∀ w ∈ W, G.Adj p w) (hr : ∀ w ∈ W, G.Adj r w) : ¬ G.Adj p r := by
  intro hpr
  exact g.cliqueFree _ ((hW.insert hr).insert (fun b hb => by
    rcases mem_insert.mp hb with h | h
    · rw [h]
      exact hpr
    · exact hp b h))

/-- A vertex of a 7-clique joined to two further vertices has at most one neighbour elsewhere. -/
theorem card_off_le_one (hdeg : ∀ v, G.degree v ≤ 9) {W : Finset V} (hW : G.IsNClique 7 W)
    {x₁ x₂ w : V} (h12 : x₁ ≠ x₂) (a1 : ∀ w ∈ W, G.Adj x₁ w) (a2 : ∀ w ∈ W, G.Adj x₂ w)
    (hw : w ∈ W) : (G.neighborFinset w \ insert x₁ (insert x₂ W)).card ≤ 1 := by
  have n1 : x₁ ∉ W := fun h => G.ne_of_adj (a1 x₁ h) rfl
  have n2 : x₂ ∉ W := fun h => G.ne_of_adj (a2 x₂ h) rfl
  have hsub : insert x₁ (insert x₂ (W.erase w)) ∪
      (G.neighborFinset w \ insert x₁ (insert x₂ W)) ⊆ G.neighborFinset w := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · rw [SimpleGraph.mem_neighborFinset]
      rcases mem_insert.mp ht with h | ht
      · rw [h]
        exact (a1 w hw).symm
      rcases mem_insert.mp ht with h | ht
      · rw [h]
        exact (a2 w hw).symm
      · exact hW.1 (mem_coe.mpr hw) (mem_coe.mpr (mem_erase.mp ht).2)
          (fun e => (mem_erase.mp ht).1 e.symm)
    · exact (mem_sdiff.mp ht).1
  have hdisj : Disjoint (insert x₁ (insert x₂ (W.erase w)))
      (G.neighborFinset w \ insert x₁ (insert x₂ W)) := by
    rw [disjoint_left]
    intro t ht ht'
    apply (mem_sdiff.mp ht').2
    rcases mem_insert.mp ht with h | ht
    · rw [h]
      exact mem_insert_self _ _
    rcases mem_insert.mp ht with h | ht
    · rw [h]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mp ht).2)
  have c1 : (insert x₂ (W.erase w)).card = (W.erase w).card + 1 :=
    card_insert_of_notMem (fun h => n2 (mem_erase.mp h).2)
  have c2 : (insert x₁ (insert x₂ (W.erase w))).card = (insert x₂ (W.erase w)).card + 1 :=
    card_insert_of_notMem (fun h => by
      rcases mem_insert.mp h with h | h
      · exact h12 h
      · exact n1 (mem_erase.mp h).2)
  have c3 := card_erase_of_mem hw
  have c4 := hW.2
  have c5 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at c5
  have c6 := hdeg w
  omega

/-- **Extension over `E₂ ∨ K₇`.**  Let `x₁`, `x₂` be joined to the 7-clique `W` and let `φ` colour the
rest.  If two vertices of `W` (possibly equal) never see the same colour on the rest, the colouring
extends to the whole graph; so this cannot happen in a counterexample. -/
theorem extend_over (g : Minimum G) {W : Finset V} (hW : G.IsNClique 7 W) {x₁ x₂ : V}
    (h12 : x₁ ≠ x₂) (a1 : ∀ w ∈ W, G.Adj x₁ w) (a2 : ∀ w ∈ W, G.Adj x₂ w) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ insert x₁ (insert x₂ W) → v ∉ insert x₁ (insert x₂ W) → G.Adj u v →
      φ u ≠ φ v)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (hsep : ∀ u v, u ∉ insert x₁ (insert x₂ W) → v ∉ insert x₁ (insert x₂ W) →
      G.Adj w₁ u → G.Adj w₂ v → φ u ≠ φ v) : False := by
  have hF : ∀ v, v ∉ insert x₁ (insert x₂ W) ↔ v ≠ x₁ ∧ v ≠ x₂ ∧ v ∉ W := by
    intro v
    simp only [mem_insert, not_or]
  obtain ⟨t, ht⟩ : ∃ t : Fin 8,
      t ∉ ((G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W)).image φ := by
    by_contra hcon
    push Not at hcon
    have hall : (univ : Finset (Fin 8)) ⊆
        ((G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W)).image φ := fun t _ => hcon t
    have h1 := card_le_card hall
    have h2 := card_image_le (s := (G.neighborFinset x₁ \ W) ∪ (G.neighborFinset x₂ \ W)) (f := φ)
    have h3 := card_union_le (G.neighborFinset x₁ \ W) (G.neighborFinset x₂ \ W)
    have h4 := card_nbrs_off_le g.degree_le hW a1
    have h5 := card_nbrs_off_le g.degree_le hW a2
    rw [card_univ, Fintype.card_fin] at h1
    omega
  have htU : ∀ i v, (i = x₁ ∨ i = x₂) → v ∉ W → G.Adj i v → φ v ≠ t := by
    intro i v hi hvW hiv e
    apply ht
    rw [← e]
    apply mem_image_of_mem
    rcases hi with h | h
    · rw [h] at hiv
      exact mem_union_left _ (mem_sdiff.mpr
        ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hiv, hvW⟩)
    · rw [h] at hiv
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hiv, hvW⟩)
  obtain ⟨ψ, hψd⟩ : ∃ ψ : V → Fin 8, ∀ v, ψ v = if v = x₁ ∨ v = x₂ then t else φ v :=
    ⟨fun v => if v = x₁ ∨ v = x₂ then t else φ v, fun _ => rfl⟩
  have hψ : ∀ u v, u ∉ W → v ∉ W → G.Adj u v → ψ u ≠ ψ v := by
    intro u v huW hvW huv
    rw [hψd u, hψd v]
    by_cases hu : u = x₁ ∨ u = x₂
    · by_cases hv : v = x₁ ∨ v = x₂
      · exfalso
        rcases hu with h | h <;> rcases hv with h' | h'
        · rw [h, h'] at huv
          exact G.ne_of_adj huv rfl
        · rw [h, h'] at huv
          exact not_adj_of_joined g hW a1 a2 huv
        · rw [h, h'] at huv
          exact not_adj_of_joined g hW a2 a1 huv
        · rw [h, h'] at huv
          exact G.ne_of_adj huv rfl
      · rw [if_pos hu, if_neg hv]
        exact fun e => htU u v hu hvW huv e.symm
    · by_cases hv : v = x₁ ∨ v = x₂
      · rw [if_neg hu, if_pos hv]
        exact htU v u hv huW huv.symm
      · rw [if_neg hu, if_neg hv]
        push Not at hu hv
        exact hφ u v ((hF u).mpr ⟨hu.1, hu.2, huW⟩) ((hF v).mpr ⟨hv.1, hv.2, hvW⟩) huv
  obtain ⟨S, hSW, hlt⟩ := Attach.exists_hall_violator W ψ hψ g.not_colorable
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  obtain ⟨q0, hq0⟩ := hSpos
  -- a neighbour outside `W` is `x₁`, `x₂` (colour `t`) or lies off `F`
  have hout : ∀ x, x ∉ W → ψ x = t ∨ (x ∉ insert x₁ (insert x₂ W) ∧ ψ x = φ x) := by
    intro x hxW
    rw [hψd x]
    by_cases hx : x = x₁ ∨ x = x₂
    · exact Or.inl (if_pos hx)
    · right
      rw [if_neg hx]
      push Not at hx
      exact ⟨(hF x).mpr ⟨hx.1, hx.2, hxW⟩, rfl⟩
  have hsix : ∀ q ∈ W, 6 ≤ ((Attach.seen G W ψ q)ᶜ).card := by
    intro q hq
    have hsub : Attach.seen G W ψ q ⊆
        insert t ((G.neighborFinset q \ insert x₁ (insert x₂ W)).image φ) := by
      intro c hc
      obtain ⟨x, hxW, hqx, hcx⟩ := Attach.mem_seen.mp hc
      rcases hout x hxW with h | ⟨hxF, h⟩
      · rw [← hcx, h]
        exact mem_insert_self _ _
      · rw [← hcx, h]
        exact mem_insert_of_mem (mem_image_of_mem φ (mem_sdiff.mpr
          ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hqx, hxF⟩))
    have h1 := card_le_card hsub
    have h2 := card_insert_le t ((G.neighborFinset q \ insert x₁ (insert x₂ W)).image φ)
    have h3 := card_image_le (s := G.neighborFinset q \ insert x₁ (insert x₂ W)) (f := φ)
    have h4 := card_off_le_one g.degree_le hW h12 a1 a2 hq
    rw [card_compl, Fintype.card_fin]
    omega
  have hU' : ((Attach.seen G W ψ q0)ᶜ).card ≤ (S.biUnion fun q => (Attach.seen G W ψ q)ᶜ).card :=
    card_le_card (subset_biUnion_of_mem (fun q => (Attach.seen G W ψ q)ᶜ) hq0)
  have h6 := hsix q0 (hSW hq0)
  have hS7 := card_le_card hSW
  have hW7 := hW.2
  by_cases hboth : w₁ ∈ S ∧ w₂ ∈ S
  · have hbig : ({t} : Finset (Fin 8))ᶜ ⊆ S.biUnion fun q => (Attach.seen G W ψ q)ᶜ := by
      intro c hc
      rw [mem_compl, mem_singleton] at hc
      rw [mem_biUnion]
      by_cases h1 : c ∈ Attach.seen G W ψ w₁
      · refine ⟨w₂, hboth.2, ?_⟩
        rw [mem_compl]
        intro h2
        obtain ⟨u, huW, hwu, hcu⟩ := Attach.mem_seen.mp h1
        obtain ⟨v, hvW, hwv, hcv⟩ := Attach.mem_seen.mp h2
        rcases hout u huW with h | ⟨huF, hu⟩
        · exact hc (hcu.symm.trans h)
        rcases hout v hvW with h | ⟨hvF, hv⟩
        · exact hc (hcv.symm.trans h)
        · exact hsep u v huF hvF hwu hwv ((hu.symm.trans hcu).trans (hcv.symm.trans hv))
      · exact ⟨w₁, hboth.1, mem_compl.mpr h1⟩
    have h7 := card_le_card hbig
    rw [card_compl, Fintype.card_fin, card_singleton] at h7
    omega
  · have hS6 : S.card ≤ 6 := by
      rcases not_and_or.mp hboth with h | h
      · have hsub : S ⊆ W.erase w₁ := fun s hs => mem_erase.mpr ⟨fun e => h (e ▸ hs), hSW hs⟩
        have h1 := card_le_card hsub
        have h2 := card_erase_of_mem hw₁
        omega
      · have hsub : S ⊆ W.erase w₂ := fun s hs => mem_erase.mpr ⟨fun e => h (e ▸ hs), hSW hs⟩
        have h1 := card_le_card hsub
        have h2 := card_erase_of_mem hw₂
        omega
    omega

/-- **Adding an edge** (Cranston and Rabern, Lemma 2.3 at `k = 9`).  Let `y ≠ y'` lie in a set `R`
and each have a neighbour outside `R`.  Either `R` has an 8-colouring separating `y` and `y'`, or
`y` and `y'` are joined to a common 7-clique inside `R`. -/
theorem add_edge (g : Minimum G) {R : Finset V} {y y' q q' : V} (hyy : y ≠ y')
    (hy : y ∈ R) (hy' : y' ∈ R) (hq : q ∉ R) (hq' : q' ∉ R) (hyq : G.Adj y q)
    (hyq' : G.Adj y' q') :
    (∃ φ : V → Fin 8, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → φ u ≠ φ v) ∧ φ y ≠ φ y') ∨
    (∃ W' : Finset V, W' ⊆ R ∧ G.IsNClique 7 W' ∧ ∀ w ∈ W', G.Adj y w ∧ G.Adj y' w) := by
  obtain ⟨G', hadj⟩ : ∃ G' : SimpleGraph V, ∀ a b, G'.Adj a b ↔
      G.Adj a b ∨ (a ≠ b ∧ ((a = y ∧ b = y') ∨ (b = y ∧ a = y'))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun a b => a = y ∧ b = y'),
      fun a b => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  haveI : DecidableRel G'.Adj := Classical.decRel _
  have hle : ∀ u v, G.Adj u v → G'.Adj u v := fun u v h => (hadj u v).mpr (Or.inl h)
  have hRne : R ≠ univ := fun h => hq (by rw [h]; exact mem_univ _)
  have hdeg' : ∀ v ∈ R, degIn G' R v ≤ 9 := by
    intro v hv
    by_cases hv1 : v = y
    · rw [hv1]
      exact degIn_gain_one g.degree_le G' (z := y') hyq hq (fun u hu => by
        rcases (hadj y u).mp hu with h | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hyy)
    · by_cases hv2 : v = y'
      · rw [hv2]
        exact degIn_gain_one g.degree_le G' (z := y) hyq' hq' (fun u hu => by
          rcases (hadj y' u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
          · exact Or.inl h
          · exact absurd h.symm hyy
          · exact Or.inr h)
      · exact degIn_gain_none g.degree_le G' (fun u hu => by
          rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩
          · exact h
          · exact absurd h hv1
          · exact absurd h hv2)
  by_cases hK : ∃ K ⊆ R, G'.IsNClique 9 K
  · right
    obtain ⟨K, hKR, hKc⟩ := hK
    have hpair : y ∈ K ∧ y' ∈ K := by
      by_contra hcon
      apply g.cliqueFree K
      refine ⟨fun a ha b hb hab => ?_, hKc.2⟩
      rcases (hadj a b).mp (hKc.1 ha hb hab) with h | ⟨-, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · exact h
      · exact (hcon ⟨e1 ▸ mem_coe.mp ha, e2 ▸ mem_coe.mp hb⟩).elim
      · exact (hcon ⟨e1 ▸ mem_coe.mp hb, e2 ▸ mem_coe.mp ha⟩).elim
    obtain ⟨hk1, hk2⟩ := hpair
    refine ⟨(K.erase y).erase y', fun w hw => hKR (mem_erase.mp (mem_erase.mp hw).2).2,
      ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb hab
      have ha' := mem_erase.mp (mem_coe.mp ha)
      have hb' := mem_erase.mp (mem_coe.mp hb)
      have ha'' := mem_erase.mp ha'.2
      have hb'' := mem_erase.mp hb'.2
      rcases (hadj a b).mp (hKc.1 (mem_coe.mpr ha''.2) (mem_coe.mpr hb''.2) hab) with
        h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd h ha''.1
      · exact absurd h hb''.1
    · have e1 := card_erase_of_mem (mem_erase.mpr ⟨hyy.symm, hk2⟩ : y' ∈ K.erase y)
      have e2 := card_erase_of_mem hk1
      have e3 := hKc.2
      omega
    · intro w hw
      have hw1 := mem_erase.mp hw
      have hw2 := mem_erase.mp hw1.2
      constructor
      · rcases (hadj y w).mp (hKc.1 (mem_coe.mpr hk1) (mem_coe.mpr hw2.2)
          (fun e => hw2.1 e.symm)) with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact h
        · exact absurd h hw1.1
        · exact absurd h hw2.1
      · rcases (hadj y' w).mp (hKc.1 (mem_coe.mpr hk2) (mem_coe.mpr hw2.2)
          (fun e => hw1.1 e.symm)) with h | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
        · exact h
        · exact absurd h hw1.1
        · exact absurd h hw2.1
  · left
    push Not at hK
    obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn_of_le G' hle hRne hdeg' hK)
    exact ⟨φ, fun u hu v hv huv => hφ u hu v hv (hle u v huv),
      hφ y hy y' hy' ((hadj y y').mpr (Or.inr ⟨hyy, Or.inl ⟨rfl, rfl⟩⟩))⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- Three different 7-cliques inside a set of at most eight vertices: the set is an 8-clique. -/
theorem three_in_eight {A₁ A₂ A₃ D : Finset V} (h₁ : G.IsNClique 7 A₁) (h₂ : G.IsNClique 7 A₂)
    (h₃ : G.IsNClique 7 A₃) (s₁ : A₁ ⊆ D) (s₂ : A₂ ⊆ D) (s₃ : A₃ ⊆ D) (hD : D.card ≤ 8)
    (n₁₂ : A₁ ≠ A₂) (n₁₃ : A₁ ≠ A₃) (n₂₃ : A₂ ≠ A₃) : G.IsNClique 8 (A₁ ∪ A₂) := by
  have miss : ∀ {A B : Finset V}, A ⊆ D → B ⊆ D → A.card = 7 → B.card = 7 →
      ∀ a ∈ D, a ∉ A → a ∉ B → A = B := by
    intro A B sA sB cA cB a ha haA haB
    have hA : A ⊆ D.erase a := fun s hs => mem_erase.mpr ⟨fun e => haA (e ▸ hs), sA hs⟩
    have hB : B ⊆ D.erase a := fun s hs => mem_erase.mpr ⟨fun e => haB (e ▸ hs), sB hs⟩
    have hc := card_erase_of_mem ha
    have eA := eq_of_subset_of_card_le hA (by omega)
    have eB := eq_of_subset_of_card_le hB (by omega)
    rw [eA, eB]
  have hadj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    by_contra hna
    have k₁ : a ∉ A₁ ∨ b ∉ A₁ := by
      by_contra h
      push Not at h
      exact hna (h₁.1 (mem_coe.mpr h.1) (mem_coe.mpr h.2) hab)
    have k₂ : a ∉ A₂ ∨ b ∉ A₂ := by
      by_contra h
      push Not at h
      exact hna (h₂.1 (mem_coe.mpr h.1) (mem_coe.mpr h.2) hab)
    have k₃ : a ∉ A₃ ∨ b ∉ A₃ := by
      by_contra h
      push Not at h
      exact hna (h₃.1 (mem_coe.mpr h.1) (mem_coe.mpr h.2) hab)
    rcases k₁ with p | p <;> rcases k₂ with q | q <;> rcases k₃ with r | r
    · exact n₁₂ (miss s₁ s₂ h₁.2 h₂.2 a ha p q)
    · exact n₁₂ (miss s₁ s₂ h₁.2 h₂.2 a ha p q)
    · exact n₁₃ (miss s₁ s₃ h₁.2 h₃.2 a ha p r)
    · exact n₂₃ (miss s₂ s₃ h₂.2 h₃.2 b hb q r)
    · exact n₂₃ (miss s₂ s₃ h₂.2 h₃.2 a ha q r)
    · exact n₁₃ (miss s₁ s₃ h₁.2 h₃.2 b hb p r)
    · exact n₁₂ (miss s₁ s₂ h₁.2 h₂.2 b hb p q)
    · exact n₁₂ (miss s₁ s₂ h₁.2 h₂.2 b hb p q)
  have hsub : A₁ ∪ A₂ ⊆ D := union_subset s₁ s₂
  have hcard : (A₁ ∪ A₂).card = 8 := by
    have h1 := card_le_card hsub
    have c₁ := h₁.2
    have c₂ := h₂.2
    have h2 : 7 < (A₁ ∪ A₂).card := by
      by_contra hle
      have e : A₁ = A₁ ∪ A₂ := eq_of_subset_of_card_le subset_union_left (by omega)
      have hA₂ : A₂ ⊆ A₁ := by
        rw [e]
        exact subset_union_right
      exact n₁₂ (eq_of_subset_of_card_le hA₂ (by omega)).symm
    omega
  exact ⟨fun a ha b hb hab => hadj a (hsub (mem_coe.mp ha)) b (hsub (mem_coe.mp hb)) hab, hcard⟩

/-- **No two vertices over a 7-clique.**  In a minimum-order counterexample there are no two distinct
vertices each adjacent to every vertex of the same 7-clique. -/
theorem no_two_over_seven (g : Minimum G) {W : Finset V} (hW : G.IsNClique 7 W) {x₁ x₂ : V}
    (h12 : x₁ ≠ x₂) (a1 : ∀ w ∈ W, G.Adj x₁ w) (a2 : ∀ w ∈ W, G.Adj x₂ w) : False := by
  have hF : ∀ v, v ∉ insert x₁ (insert x₂ W) ↔ v ≠ x₁ ∧ v ≠ x₂ ∧ v ∉ W := by
    intro v
    simp only [mem_insert, not_or]
  have hRmem : ∀ v, v ∈ univ \ insert x₁ (insert x₂ W) ↔ v ∉ insert x₁ (insert x₂ W) := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and]
  have hRne : univ \ insert x₁ (insert x₂ W) ≠ univ := by
    intro h
    have h' : x₁ ∈ univ \ insert x₁ (insert x₂ W) := by rw [h]; exact mem_univ _
    exact (hRmem x₁).mp h' (mem_insert_self _ _)
  have hWF : ∀ v ∈ W, v ∉ univ \ insert x₁ (insert x₂ W) := fun v hv h =>
    (hRmem v).mp h (mem_insert_of_mem (mem_insert_of_mem hv))
  obtain ⟨w₀, hw₀⟩ : W.Nonempty := by
    rw [← card_pos, hW.2]
    norm_num
  haveI : Nonempty V := ⟨w₀⟩
  -- every vertex of `W` has exactly one neighbour off `F`
  have hoff : ∀ w ∈ W, ∃ z, z ∉ insert x₁ (insert x₂ W) ∧ G.Adj w z ∧
      ∀ u, u ∉ insert x₁ (insert x₂ W) → G.Adj w u → u = z := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have hnone : ∀ u, u ∉ insert x₁ (insert x₂ W) → ¬ G.Adj w u := by
      intro u hu hwu
      obtain ⟨u', hu', hwu', hne⟩ := hcon u hu hwu
      have hsub : ({u, u'} : Finset V) ⊆ G.neighborFinset w \ insert x₁ (insert x₂ W) := by
        intro s hs
        rcases mem_insert.mp hs with h | h
        · rw [h]
          exact mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hwu, hu⟩
        · rw [mem_singleton.mp h]
          exact mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hwu', hu'⟩
      have h1 := card_le_card hsub
      have h2 := card_off_le_one g.degree_le hW h12 a1 a2 hw
      have h3 : ({u, u'} : Finset V).card = 2 := card_pair (fun e => hne e.symm)
      omega
    obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn hRne)
    exact extend_over g hW h12 a1 a2 φ
      (fun u v hu hv huv => hφ u ((hRmem u).mpr hu) v ((hRmem v).mpr hv) huv) hw hw
      (fun u v hu _ hwu _ => (hnone u hu hwu).elim)
  choose! z hzF hwz hzu using hoff
  -- two vertices of `W` with different outside neighbours: a 7-clique joined to both neighbours
  have hP : ∀ w ∈ W, ∀ w' ∈ W, z w ≠ z w' → ∃ W' : Finset V,
      W' ⊆ univ \ insert x₁ (insert x₂ W) ∧ G.IsNClique 7 W' ∧
        ∀ v ∈ W', G.Adj (z w) v ∧ G.Adj (z w') v := by
    intro w hw w' hw' hne
    rcases add_edge g hne ((hRmem _).mpr (hzF w hw)) ((hRmem _).mpr (hzF w' hw'))
      (hWF w hw) (hWF w' hw') (hwz w hw).symm (hwz w' hw').symm with ⟨φ, hφ, hd⟩ | h
    · exfalso
      exact extend_over g hW h12 a1 a2 φ
        (fun u v hu hv huv => hφ u ((hRmem u).mpr hu) v ((hRmem v).mpr hv) huv) hw hw'
        (fun u v hu hv hwu hwv => by
          rw [hzu w hw u hu hwu, hzu w' hw' v hv hwv]
          exact hd)
    · exact h
  -- a vertex joined to a 7-clique off `F` has at most two neighbours in `W`
  have hm : ∀ (p : V) (W' : Finset V), W' ⊆ univ \ insert x₁ (insert x₂ W) → G.IsNClique 7 W' →
      (∀ v ∈ W', G.Adj p v) → (W.filter fun w => G.Adj p w).card ≤ 2 := by
    intro p W' hW'R hW' hpW'
    have hsub : W' ∪ (W.filter fun w => G.Adj p w) ⊆ G.neighborFinset p := by
      intro s hs
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_union.mp hs with h | h
      · exact hpW' s h
      · exact (mem_filter.mp h).2
    have hdisj : Disjoint W' (W.filter fun w => G.Adj p w) := by
      rw [disjoint_left]
      intro s hs hs'
      exact hWF s (mem_filter.mp hs').1 (hW'R hs)
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hW'.2, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := g.degree_le p
    omega
  -- a second outside neighbour
  obtain ⟨wa, hwa, hna⟩ : ∃ w ∈ W, z w ≠ z w₀ := by
    by_contra hcon
    push Not at hcon
    have hyF := (hF _).mp (hzF w₀ hw₀)
    exact no_three_over_seven g hW h12 (fun e => hyF.1 e.symm) (fun e => hyF.2.1 e.symm) a1 a2
      (fun w hw => by
        have h := (hwz w hw).symm
        rw [hcon w hw] at h
        exact h)
  obtain ⟨W₁, hW₁R, hW₁, hW₁j⟩ := hP w₀ hw₀ wa hwa hna.symm
  have m0 := hm (z w₀) W₁ hW₁R hW₁ (fun v hv => (hW₁j v hv).1)
  have ma := hm (z wa) W₁ hW₁R hW₁ (fun v hv => (hW₁j v hv).2)
  -- a third
  obtain ⟨wb, hwb, hb0, hba⟩ : ∃ w ∈ W, ¬ G.Adj (z w₀) w ∧ ¬ G.Adj (z wa) w := by
    by_contra hcon
    push Not at hcon
    have hsub : W ⊆ (W.filter fun w => G.Adj (z w₀) w) ∪ (W.filter fun w => G.Adj (z wa) w) := by
      intro w hw
      by_cases h : G.Adj (z w₀) w
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, hcon w hw h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (W.filter fun w => G.Adj (z w₀) w) (W.filter fun w => G.Adj (z wa) w)
    have h3 := hW.2
    omega
  have hnb0 : z wb ≠ z w₀ := fun e => hb0 (by rw [← e]; exact (hwz wb hwb).symm)
  have hnba : z wb ≠ z wa := fun e => hba (by rw [← e]; exact (hwz wb hwb).symm)
  obtain ⟨W₂, hW₂R, hW₂, hW₂j⟩ := hP w₀ hw₀ wb hwb hnb0.symm
  have mb := hm (z wb) W₂ hW₂R hW₂ (fun v hv => (hW₂j v hv).2)
  -- a fourth
  obtain ⟨wc, hwc, hc0, hca, hcb⟩ :
      ∃ w ∈ W, ¬ G.Adj (z w₀) w ∧ ¬ G.Adj (z wa) w ∧ ¬ G.Adj (z wb) w := by
    by_contra hcon
    push Not at hcon
    have hsub : W ⊆ (W.filter fun w => G.Adj (z w₀) w) ∪
        ((W.filter fun w => G.Adj (z wa) w) ∪ (W.filter fun w => G.Adj (z wb) w)) := by
      intro w hw
      by_cases h : G.Adj (z w₀) w
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h⟩)
      · by_cases h' : G.Adj (z wa) w
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hw, h'⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hw, hcon w hw h h'⟩))
    have h1 := card_le_card hsub
    have h2 := card_union_le (W.filter fun w => G.Adj (z w₀) w)
      ((W.filter fun w => G.Adj (z wa) w) ∪ (W.filter fun w => G.Adj (z wb) w))
    have h3 := card_union_le (W.filter fun w => G.Adj (z wa) w) (W.filter fun w => G.Adj (z wb) w)
    have h4 := hW.2
    omega
  have hnc0 : z wc ≠ z w₀ := fun e => hc0 (by rw [← e]; exact (hwz wc hwc).symm)
  have hnca : z wc ≠ z wa := fun e => hca (by rw [← e]; exact (hwz wc hwc).symm)
  have hncb : z wc ≠ z wb := fun e => hcb (by rw [← e]; exact (hwz wc hwc).symm)
  obtain ⟨W₃, hW₃R, hW₃, hW₃j⟩ := hP w₀ hw₀ wc hwc hnc0.symm
  -- the three 7-cliques are different
  have n12 : W₁ ≠ W₂ := fun e =>
    no_three_over_seven g hW₁ hna.symm hnb0.symm hnba.symm (fun v hv => (hW₁j v hv).1)
      (fun v hv => (hW₁j v hv).2) (fun v hv => (hW₂j v (e ▸ hv)).2)
  have n13 : W₁ ≠ W₃ := fun e =>
    no_three_over_seven g hW₁ hna.symm hnc0.symm hnca.symm (fun v hv => (hW₁j v hv).1)
      (fun v hv => (hW₁j v hv).2) (fun v hv => (hW₃j v (e ▸ hv)).2)
  have n23 : W₂ ≠ W₃ := fun e =>
    no_three_over_seven g hW₂ hnb0.symm hnc0.symm hncb.symm (fun v hv => (hW₂j v hv).1)
      (fun v hv => (hW₂j v hv).2) (fun v hv => (hW₃j v (e ▸ hv)).2)
  -- all three lie among the at most eight neighbours of `z w₀` outside `W`
  have hD : (G.neighborFinset (z w₀) \ W).card ≤ 8 := by
    have hsub : insert w₀ (G.neighborFinset (z w₀) \ W) ⊆ G.neighborFinset (z w₀) := by
      intro s hs
      rcases mem_insert.mp hs with h | h
      · rw [h, SimpleGraph.mem_neighborFinset]
        exact (hwz w₀ hw₀).symm
      · exact (mem_sdiff.mp h).1
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hw₀),
      SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := g.degree_le (z w₀)
    omega
  have inD : ∀ W' : Finset V, W' ⊆ univ \ insert x₁ (insert x₂ W) →
      (∀ v ∈ W', G.Adj (z w₀) v) → W' ⊆ G.neighborFinset (z w₀) \ W := by
    intro W' hR hj v hv
    exact mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hj v hv,
      fun h => hWF v h (hR hv)⟩
  have h8 := three_in_eight hW₁ hW₂ hW₃ (inD W₁ hW₁R fun v hv => (hW₁j v hv).1)
    (inD W₂ hW₂R fun v hv => (hW₂j v hv).1) (inD W₃ hW₃R fun v hv => (hW₃j v hv).1) hD n12 n13 n23
  exact g.cliqueFree _ (h8.insert (fun b hb => by
    rcases mem_union.mp hb with h | h
    · exact (hW₁j b h).1
    · exact (hW₂j b h).1))

/-- **Two low vertices of an 8-clique share their outside neighbour.** -/
theorem two_low_same (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q₁ q₂ x₁ x₂ : V}
    (h₁ : q₁ ∈ Q) (h₂ : q₂ ∈ Q)
    (o₁ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₁ x) = {x₁})
    (o₂ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₂ x) = {x₂}) : x₁ = x₂ := by
  by_contra hx
  obtain ⟨-, W, hW, -, hj⟩ := two_low g hQ h₁ h₂ o₁ o₂ hx
  exact no_two_over_seven g hW hx (fun w hw => (hj w hw).1) (fun w hw => (hj w hw).2)

/-- **No vertex outside an 8-clique sees seven of its vertices.** -/
theorem not_seven_of_eight (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q x : V}
    (hq : q ∈ Q) (hx : x ∉ Q) (hj : ∀ w ∈ Q.erase q, G.Adj x w) : False := by
  have hW : G.IsNClique 7 (Q.erase q) := by
    refine ⟨fun a ha b hb hab => hQ.1 (mem_coe.mpr (mem_erase.mp (mem_coe.mp ha)).2)
      (mem_coe.mpr (mem_erase.mp (mem_coe.mp hb)).2) hab, ?_⟩
    have e1 := card_erase_of_mem hq
    have e2 := hQ.2
    omega
  have hqx : q ≠ x := fun e => hx (e ▸ hq)
  exact no_two_over_seven g hW (x₁ := q) (x₂ := x) hqx
    (fun w hw => hQ.1 (mem_coe.mpr hq) (mem_coe.mpr (mem_erase.mp hw).2)
      (fun e => (mem_erase.mp hw).1 e.symm)) hj

/-! ### A vertex outside an 8-clique sees at most three of its vertices

Towards Corollary 2.11 of Cranston and Rabern (which gives "at most one"). -/

/-- Neighbours of a vertex of an 8-clique outside the clique: at most two. -/
theorem card_nbrs_off_eight (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    {q : V} (hq : q ∈ Q) : (G.neighborFinset q \ Q).card ≤ 2 := by
  have hsub : Q.erase q ⊆ G.neighborFinset q := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hQ.1 (mem_coe.mpr hq) (mem_coe.mpr (mem_erase.mp hw).2)
      (fun e => (mem_erase.mp hw).1 e.symm)
  have hsub2 : G.neighborFinset q \ Q ⊆ G.neighborFinset q \ Q.erase q := by
    intro w hw
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hw).1, fun h => (mem_sdiff.mp hw).2 (mem_erase.mp h).2⟩
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_le_card hsub2
  have h3 := card_erase_of_mem hq
  have h4 := hQ.2
  have h5 := hdeg q
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h5
  omega

/-- A 7-subset of an 8-set that misses `v` contains every other element. -/
theorem mem_of_seven {Q S : Finset V} (hQ : Q.card = 8) (hS : S ⊆ Q) (h7 : S.card = 7) {v w : V}
    (hv : v ∈ Q) (hvS : v ∉ S) (hw : w ∈ Q) (hne : w ≠ v) : w ∈ S := by
  by_contra hwS
  have hsub : S ⊆ (Q.erase v).erase w := fun s hs =>
    mem_erase.mpr ⟨fun e => hwS (e ▸ hs), mem_erase.mpr ⟨fun e => hvS (e ▸ hs), hS hs⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_erase_of_mem (mem_erase.mpr ⟨hne, hw⟩ : w ∈ Q.erase v)
  have h3 := card_erase_of_mem hv
  omega

/-- A colour missing from the images of two sets with at most seven elements together. -/
theorem exists_colour (φ : V → Fin 8) (P₁ P₂ : Finset V) (h : P₁.card + P₂.card ≤ 7) :
    ∃ s : Fin 8, (∀ v ∈ P₁, φ v ≠ s) ∧ ∀ v ∈ P₂, φ v ≠ s := by
  by_contra hcon
  push Not at hcon
  have hall : (univ : Finset (Fin 8)) ⊆ (P₁ ∪ P₂).image φ := by
    intro s _
    by_contra hs
    obtain ⟨v, hv, e⟩ := hcon s (fun v hv e => hs (by
      rw [← e]
      exact mem_image_of_mem φ (mem_union_left _ hv)))
    exact hs (by
      rw [← e]
      exact mem_image_of_mem φ (mem_union_right _ hv))
  have h1 := card_le_card hall
  have h2 := card_image_le (s := P₁ ∪ P₂) (f := φ)
  have h3 := card_union_le P₁ P₂
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-- Extend a colouring of the rest to `x` with a colour not used on its neighbours there. -/
theorem psi_of (x : V) {Q : Finset V} (φ : V → Fin 8) (s : Fin 8)
    (hφ : ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj u v → φ u ≠ φ v)
    (hs : ∀ v, v ∉ insert x Q → G.Adj x v → φ v ≠ s) :
    ∃ ψ : V → Fin 8, ψ x = s ∧ (∀ v, v ≠ x → ψ v = φ v) ∧
      ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → ψ u ≠ ψ v := by
  have hF : ∀ w, w ∉ Q → w ≠ x → w ∉ insert x Q := fun w hw hwx h => by
    rcases mem_insert.mp h with h | h
    · exact hwx h
    · exact hw h
  refine ⟨fun v => if v = x then s else φ v, if_pos rfl, fun v hv => if_neg hv, ?_⟩
  intro u v hu hv huv
  show (if u = x then s else φ u) ≠ (if v = x then s else φ v)
  by_cases hux : u = x
  · by_cases hvx : v = x
    · rw [hux, hvx] at huv
      exact (G.ne_of_adj huv rfl).elim
    · rw [if_pos hux, if_neg hvx]
      rw [hux] at huv
      exact fun e => hs v (hF v hv hvx) huv e.symm
  · by_cases hvx : v = x
    · rw [if_neg hux, if_pos hvx]
      rw [hvx] at huv
      exact hs u (hF u hu hux) huv.symm
    · rw [if_neg hux, if_neg hvx]
      exact hφ u v (hF u hu hux) (hF v hv hvx) huv

/-- **Extension at an 8-clique and a vertex `x`, first form.**  Two neighbours `a₁`, `a₂` of `x` in `Q`
never see the same colour off `Q + x`, and `x` has at most five neighbours there: impossible. -/
theorem ext_sep (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x a₁ a₂ b₀ : V}
    (hx : x ∉ Q) (ha₁ : a₁ ∈ Q) (ha₂ : a₂ ∈ Q) (hb₀ : b₀ ∈ Q) (h12 : a₁ ≠ a₂)
    (hxa₁ : G.Adj x a₁) (hxa₂ : G.Adj x a₂) (hxb : ¬ G.Adj x b₀)
    (hX : (G.neighborFinset x \ insert x Q).card ≤ 5) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj u v → φ u ≠ φ v)
    (hsep : ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj a₁ u → G.Adj a₂ v → φ u ≠ φ v) :
    False := by
  have hF : ∀ w, w ∉ Q → w ≠ x → w ∉ insert x Q := fun w hw hwx h => by
    rcases mem_insert.mp h with h | h
    · exact hwx h
    · exact hw h
  have hb2 := card_nbrs_off_eight g.degree_le hQ hb₀
  obtain ⟨s, hs1, hs2⟩ := exists_colour φ (G.neighborFinset x \ insert x Q)
    (G.neighborFinset b₀ \ Q) (by omega)
  obtain ⟨ψ, hψx, hψo, hψ⟩ := psi_of x φ s hφ (fun v hv hxv => hs1 v (mem_sdiff.mpr
    ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hxv, hv⟩))
  have hsa : ∀ a, G.Adj x a → s ∈ Attach.seen G Q ψ a := fun a hxa =>
    Attach.mem_seen.mpr ⟨x, hx, hxa.symm, hψx⟩
  have hsb : s ∉ Attach.seen G Q ψ b₀ := by
    intro h
    obtain ⟨w, hwQ, hbw, hw⟩ := Attach.mem_seen.mp h
    have hwx : w ≠ x := fun e => hxb (by rw [← e]; exact hbw.symm)
    rw [hψo w hwx] at hw
    exact hs2 w (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hbw, hwQ⟩) hw
  have hboth : ∀ c, c ∈ Attach.seen G Q ψ a₁ → c ∈ Attach.seen G Q ψ a₂ → c = s := by
    intro c h1 h2
    obtain ⟨u, huQ, hau, hu⟩ := Attach.mem_seen.mp h1
    obtain ⟨v, hvQ, hav, hv⟩ := Attach.mem_seen.mp h2
    by_cases hux : u = x
    · rw [← hu, hux, hψx]
    · by_cases hvx : v = x
      · rw [← hv, hvx, hψx]
      · exfalso
        rw [hψo u hux] at hu
        rw [hψo v hvx] at hv
        exact hsep u v (hF u huQ hux) (hF v hvQ hvx) hau hav (hu.trans hv.symm)
  have hba₁ : b₀ ≠ a₁ := fun e => hxb (by rw [e]; exact hxa₁)
  have hba₂ : b₀ ≠ a₂ := fun e => hxb (by rw [e]; exact hxa₂)
  rcases Attach.k8_alternative Q hQ.2 (fun q hq => out_card_le g.degree_le hQ hq) ψ hψ
    g.not_colorable with ⟨c, hc⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
  · have e := hboth c (hc a₁ ha₁) (hc a₂ ha₂)
    have h := hc b₀ hb₀
    rw [e] at h
    exact hsb h
  · by_cases h1 : a₁ ∈ S
    · by_cases h2 : a₂ ∈ S
      · have hsub : C ⊆ {s} := by
          intro c hcC
          rw [mem_singleton]
          refine hboth c ?_ ?_
          · rw [hSC a₁ h1]
            exact hcC
          · rw [hSC a₂ h2]
            exact hcC
        have h3 := card_le_card hsub
        rw [card_singleton] at h3
        omega
      · have hbS := mem_of_seven hQ.2 hS hS7 ha₂ h2 hb₀ hba₂
        have h3 := hsa a₁ hxa₁
        rw [hSC a₁ h1, ← hSC b₀ hbS] at h3
        exact hsb h3
    · have hbS := mem_of_seven hQ.2 hS hS7 ha₁ h1 hb₀ hba₁
      have haS := mem_of_seven hQ.2 hS hS7 ha₁ h1 ha₂ h12.symm
      have h3 := hsa a₂ hxa₂
      rw [hSC a₂ haS, ← hSC b₀ hbS] at h3
      exact hsb h3

/-- **Extension at an 8-clique and a vertex `x`, second form.**  A second vertex `o` is adjacent to two
neighbours `a`, `a'` of `x` in `Q`; `a` has no further neighbour; `b₁` in `Q` sees neither `x` nor `o`
and no neighbour of `b₁` off `Q + x` has the colour of `o`: impossible. -/
theorem ext_twin (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x o a a' b₀ b₁ : V}
    (hx : x ∉ Q) (ho : o ∉ Q) (hox : o ≠ x) (ha : a ∈ Q) (ha' : a' ∈ Q) (haa : a ≠ a')
    (hb₀ : b₀ ∈ Q) (hb₁ : b₁ ∈ Q) (hbb : b₀ ≠ b₁)
    (hxa : G.Adj x a) (hxa' : G.Adj x a') (hoa : G.Adj o a) (hoa' : G.Adj o a')
    (hxb₀ : ¬ G.Adj x b₀) (hxb₁ : ¬ G.Adj x b₁)
    (honly : ∀ u, u ∉ Q → G.Adj a u → u = x ∨ u = o)
    (hX : (G.neighborFinset x \ insert x Q).card ≤ 5) (φ : V → Fin 8)
    (hφ : ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj u v → φ u ≠ φ v)
    (hsep : ∀ p, p ∉ insert x Q → G.Adj b₁ p → φ p ≠ φ o) : False := by
  have hF : ∀ w, w ∉ Q → w ≠ x → w ∉ insert x Q := fun w hw hwx h => by
    rcases mem_insert.mp h with h | h
    · exact hwx h
    · exact hw h
  have hb2 := card_nbrs_off_eight g.degree_le hQ hb₀
  obtain ⟨s, hs1, hs2⟩ := exists_colour φ (G.neighborFinset x \ insert x Q)
    (G.neighborFinset b₀ \ Q) (by omega)
  obtain ⟨ψ, hψx, hψo, hψ⟩ := psi_of x φ s hφ (fun v hv hxv => hs1 v (mem_sdiff.mpr
    ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hxv, hv⟩))
  have hsa : ∀ q, G.Adj x q → s ∈ Attach.seen G Q ψ q := fun q hxq =>
    Attach.mem_seen.mpr ⟨x, hx, hxq.symm, hψx⟩
  have hta : ∀ q, G.Adj o q → φ o ∈ Attach.seen G Q ψ q := fun q hoq =>
    Attach.mem_seen.mpr ⟨o, ho, hoq.symm, hψo o hox⟩
  have hsb : s ∉ Attach.seen G Q ψ b₀ := by
    intro h
    obtain ⟨w, hwQ, hbw, hw⟩ := Attach.mem_seen.mp h
    have hwx : w ≠ x := fun e => hxb₀ (by rw [← e]; exact hbw.symm)
    rw [hψo w hwx] at hw
    exact hs2 w (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hbw, hwQ⟩) hw
  have htb : φ o ∉ Attach.seen G Q ψ b₁ := by
    intro h
    obtain ⟨w, hwQ, hbw, hw⟩ := Attach.mem_seen.mp h
    have hwx : w ≠ x := fun e => hxb₁ (by rw [← e]; exact hbw.symm)
    rw [hψo w hwx] at hw
    exact hsep w (hF w hwQ hwx) hbw hw
  rcases Attach.k8_alternative Q hQ.2 (fun q hq => out_card_le g.degree_le hQ hq) ψ hψ
    g.not_colorable with ⟨c, hc⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
  · obtain ⟨u, huQ, hau, hu⟩ := Attach.mem_seen.mp (hc a ha)
    rcases honly u huQ hau with h | h
    · have h0 := hc b₀ hb₀
      rw [← hu, h, hψx] at h0
      exact hsb h0
    · have h1 := hc b₁ hb₁
      rw [← hu, h, hψo o hox] at h1
      exact htb h1
  · have fin : ∀ p, p ∈ S → G.Adj x p → G.Adj o p → False := by
      intro p hp hxp hop
      by_cases hb : b₀ ∈ S
      · have h3 := hsa p hxp
        rw [hSC p hp, ← hSC b₀ hb] at h3
        exact hsb h3
      · have hb1 := mem_of_seven hQ.2 hS hS7 hb₀ hb hb₁ hbb.symm
        have h3 := hta p hop
        rw [hSC p hp, ← hSC b₁ hb1] at h3
        exact htb h3
    by_cases haS : a ∈ S
    · exact fin a haS hxa hoa
    · exact fin a' (mem_of_seven hQ.2 hS hS7 ha haS ha' haa.symm) hxa' hoa'

/-- **A vertex outside an 8-clique sees at most three of its vertices** (minimum-order
counterexample). -/
theorem le_three_of_eight (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x : V}
    (hx : x ∉ Q) : (Q.filter fun q => G.Adj x q).card ≤ 3 := by
  by_contra hcon
  have h4 : 4 ≤ (Q.filter fun q => G.Adj x q).card := by omega
  have hF : ∀ w, w ∉ Q → w ≠ x → w ∉ insert x Q := fun w hw hwx h => by
    rcases mem_insert.mp h with h | h
    · exact hwx h
    · exact hw h
  have hFi : ∀ w, w ∉ insert x Q → w ∉ Q ∧ w ≠ x := fun w h =>
    ⟨fun h' => h (mem_insert_of_mem h'), fun e => h (by rw [e]; exact mem_insert_self _ _)⟩
  -- two vertices of `Q` not adjacent to `x`
  obtain ⟨b₀, hb₀, b₁, hb₁, hbb, hxb₀, hxb₁⟩ :
      ∃ b₀ ∈ Q, ∃ b₁ ∈ Q, b₀ ≠ b₁ ∧ ¬ G.Adj x b₀ ∧ ¬ G.Adj x b₁ := by
    by_contra hB
    push Not at hB
    by_cases hq : ∃ q ∈ Q, ¬ G.Adj x q
    · obtain ⟨q, hqQ, hxq⟩ := hq
      exact not_seven_of_eight g hQ hqQ hx (fun w hw =>
        hB q hqQ w (mem_erase.mp hw).2 (fun e => (mem_erase.mp hw).1 e.symm) hxq)
    · push Not at hq
      exact g.cliqueFree _ (hQ.insert (fun b hb => hq b hb))
  -- two neighbours of `x` in `Q`
  obtain ⟨a₁, ha₁f, a₂, ha₂f, h12⟩ :=
    one_lt_card.mp (by omega : 1 < (Q.filter fun q => G.Adj x q).card)
  have ha₁ := (mem_filter.mp ha₁f).1
  have hxa₁ := (mem_filter.mp ha₁f).2
  have ha₂ := (mem_filter.mp ha₂f).1
  have hxa₂ := (mem_filter.mp ha₂f).2
  have hX : (G.neighborFinset x \ insert x Q).card ≤ 5 := by
    have hsub : (Q.filter fun q => G.Adj x q) ∪ (G.neighborFinset x \ insert x Q) ⊆
        G.neighborFinset x := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · rw [SimpleGraph.mem_neighborFinset]
        exact (mem_filter.mp h).2
      · exact (mem_sdiff.mp h).1
    have hdisj : Disjoint (Q.filter fun q => G.Adj x q) (G.neighborFinset x \ insert x Q) := by
      rw [disjoint_left]
      intro w hw hw'
      exact (mem_sdiff.mp hw').2 (mem_insert_of_mem (mem_filter.mp hw).1)
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 := g.degree_le x
    omega
  -- a neighbour of `x` in `Q` has at most one neighbour off `Q + x`
  have hoff : ∀ a ∈ Q, G.Adj x a → ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj a u →
      G.Adj a v → u = v := by
    intro a ha hxa u v hu hv hau hav
    by_contra hne
    have hsub : insert u (insert v (insert x (Q.erase a))) ⊆ G.neighborFinset a := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_insert.mp hw with h | hw
      · rw [h]
        exact hau
      rcases mem_insert.mp hw with h | hw
      · rw [h]
        exact hav
      rcases mem_insert.mp hw with h | hw
      · rw [h]
        exact hxa.symm
      · exact hQ.1 (mem_coe.mpr ha) (mem_coe.mpr (mem_erase.mp hw).2)
          (fun e => (mem_erase.mp hw).1 e.symm)
    have c1 : (insert x (Q.erase a)).card = (Q.erase a).card + 1 :=
      card_insert_of_notMem (fun h => hx (mem_erase.mp h).2)
    have c2 : (insert v (insert x (Q.erase a))).card = (insert x (Q.erase a)).card + 1 :=
      card_insert_of_notMem (fun h => hv (by
        rcases mem_insert.mp h with h | h
        · rw [h]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_erase.mp h).2))
    have c3 : (insert u (insert v (insert x (Q.erase a)))).card =
        (insert v (insert x (Q.erase a))).card + 1 :=
      card_insert_of_notMem (fun h => by
        rcases mem_insert.mp h with h | h
        · exact hne h
        · exact hu (by
            rcases mem_insert.mp h with h | h
            · rw [h]
              exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_erase.mp h).2))
    have c4 := card_erase_of_mem ha
    have c5 := hQ.2
    have c6 := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at c6
    have c7 := g.degree_le a
    omega
  have hRmem : ∀ v, v ∈ univ \ insert x Q ↔ v ∉ insert x Q := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and]
  have hRne : univ \ insert x Q ≠ univ := by
    intro h
    have h' : x ∈ univ \ insert x Q := by rw [h]; exact mem_univ _
    exact (hRmem x).mp h' (mem_insert_self _ _)
  have hQR : ∀ q ∈ Q, q ∉ univ \ insert x Q := fun q hq h =>
    (hRmem q).mp h (mem_insert_of_mem hq)
  -- first form: two neighbours of `x` that can be separated
  by_cases hsepable : ∃ a ∈ Q, ∃ a' ∈ Q, a ≠ a' ∧ G.Adj x a ∧ G.Adj x a' ∧
      ∃ φ : V → Fin 8, (∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj u v → φ u ≠ φ v) ∧
        ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj a u → G.Adj a' v → φ u ≠ φ v
  · obtain ⟨a, ha, a', ha', hne, hxa, hxa', φ, hφ, hsep⟩ := hsepable
    exact ext_sep g hQ hx ha ha' hb₀ hne hxa hxa' hxb₀ hX φ hφ hsep
  -- otherwise every neighbour of `x` in `Q` has a neighbour off `Q + x`, the same for all
  obtain ⟨φ₀, hφ₀⟩ := fin_of_colOn (g.childMinimal.colOn hRne)
  have hφ₀' : ∀ u v, u ∉ insert x Q → v ∉ insert x Q → G.Adj u v → φ₀ u ≠ φ₀ v :=
    fun u v hu hv huv => hφ₀ u ((hRmem u).mpr hu) v ((hRmem v).mpr hv) huv
  have hhas : ∀ a ∈ Q, G.Adj x a → ∃ u, u ∉ insert x Q ∧ G.Adj a u := by
    intro a ha hxa
    by_contra hnone
    push Not at hnone
    obtain ⟨a', ha', hne, hxa'⟩ : ∃ a' ∈ Q, a ≠ a' ∧ G.Adj x a' := by
      by_cases e : a = a₁
      · exact ⟨a₂, ha₂, by rw [e]; exact h12, hxa₂⟩
      · exact ⟨a₁, ha₁, e, hxa₁⟩
    exact hsepable ⟨a, ha, a', ha', hne, hxa, hxa', φ₀, hφ₀',
      fun u v hu _ hau _ => (hnone u hu hau).elim⟩
  obtain ⟨o, hoF, ha₁o⟩ := hhas a₁ ha₁ hxa₁
  have hall : ∀ a ∈ Q, G.Adj x a → ∀ u, u ∉ insert x Q → G.Adj a u → u = o := by
    intro a ha hxa u hu hau
    by_contra hne
    have haa : a ≠ a₁ := fun e => hne (hoff a₁ ha₁ hxa₁ u o hu hoF (e ▸ hau) ha₁o)
    rcases add_edge g hne ((hRmem u).mpr hu) ((hRmem o).mpr hoF) (hQR a ha) (hQR a₁ ha₁)
      hau.symm ha₁o.symm with ⟨φ, hφ, hd⟩ | ⟨W', -, hW', hj⟩
    · exact hsepable ⟨a, ha, a₁, ha₁, haa, hxa, hxa₁, φ,
        fun u' v' hu' hv' huv => hφ u' ((hRmem u').mpr hu') v' ((hRmem v').mpr hv') huv,
        fun u' v' hu' hv' hau' hav' => by
          rw [hoff a ha hxa u' u hu' hu hau' hau, hoff a₁ ha₁ hxa₁ v' o hv' hoF hav' ha₁o]
          exact hd⟩
    · exact no_two_over_seven g hW' hne (fun w hw => (hj w hw).1) (fun w hw => (hj w hw).2)
  have hoA : ∀ a ∈ Q, G.Adj x a → G.Adj o a := by
    intro a ha hxa
    obtain ⟨u, hu, hau⟩ := hhas a ha hxa
    rw [hall a ha hxa u hu hau] at hau
    exact hau.symm
  obtain ⟨hoQ, hox⟩ := hFi o hoF
  obtain ⟨b, hb, hxb, hob⟩ : ∃ b ∈ Q, ¬ G.Adj x b ∧ ¬ G.Adj o b := by
    by_contra hno
    push Not at hno
    exact g.cliqueFree _ (hQ.insert (fun q hq => by
      by_cases hxq : G.Adj x q
      · exact hoA q hq hxq
      · exact hno q hq hxq))
  obtain ⟨b', hb', hbb', hxb'⟩ : ∃ b' ∈ Q, b' ≠ b ∧ ¬ G.Adj x b' := by
    by_cases e : b₀ = b
    · exact ⟨b₁, hb₁, fun e' => hbb (e.trans e'.symm), hxb₁⟩
    · exact ⟨b₀, hb₀, e, hxb₀⟩
  -- join `o` to the neighbours of `b` off `Q + x`
  obtain ⟨G', hadj⟩ : ∃ G' : SimpleGraph V, ∀ u v, G'.Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧
      ((u = o ∧ (v ∉ insert x Q ∧ G.Adj b v)) ∨ (v = o ∧ (u ∉ insert x Q ∧ G.Adj b u)))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun u v => u = o ∧ (v ∉ insert x Q ∧ G.Adj b v)),
      fun u v => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  haveI : DecidableRel G'.Adj := Classical.decRel _
  have hle : ∀ u v, G.Adj u v → G'.Adj u v := fun u v h => (hadj u v).mpr (Or.inl h)
  have ho7 : degIn G' (univ \ insert x Q) o ≤ 7 := by
    have hsub : anchors G' (univ \ insert x Q) o ⊆
        (G.neighborFinset o \ (Q.filter fun q => G.Adj x q)) ∪ (G.neighborFinset b \ Q) := by
      intro u hu
      obtain ⟨huR, hou⟩ := mem_anchors.mp hu
      have huF := (hRmem u).mp huR
      rcases (hadj o u).mp hou with h | ⟨-, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩
      · exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h,
          fun h' => (hFi u huF).1 (mem_filter.mp h').1⟩)
      · exact mem_union_right _ (mem_sdiff.mpr
          ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h, (hFi u huF).1⟩)
      · exact (hob h.symm).elim
    have hsubA : (Q.filter fun q => G.Adj x q) ⊆ G.neighborFinset o := by
      intro q hq
      rw [SimpleGraph.mem_neighborFinset]
      exact hoA q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset o \ (Q.filter fun q => G.Adj x q))
      (G.neighborFinset b \ Q)
    have h3 := card_sdiff_add_card_eq_card hsubA
    have h5 := g.degree_le o
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h5
    have h6 := card_nbrs_off_eight g.degree_le hQ hb
    show (anchors G' (univ \ insert x Q) o).card ≤ 7
    omega
  have hdeg' : ∀ v ∈ univ \ insert x Q, degIn G' (univ \ insert x Q) v ≤ 9 := by
    intro v hv
    by_cases hvo : v = o
    · rw [hvo]
      omega
    · by_cases hbv : G.Adj b v
      · exact degIn_gain_one g.degree_le G' (z := o) hbv.symm (hQR b hb) (fun u hu => by
          rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
          · exact Or.inl h
          · exact absurd h hvo
          · exact Or.inr h)
      · exact degIn_gain_none g.degree_le G' (fun u hu => by
          rcases (hadj v u).mp hu with h | ⟨-, ⟨h, -⟩ | ⟨-, -, h⟩⟩
          · exact h
          · exact absurd h hvo
          · exact absurd h hbv)
  have hK' : ∀ K ⊆ univ \ insert x Q, ¬ G'.IsNClique 9 K := by
    intro K hKR hK
    by_cases hoK : o ∈ K
    · have hsub : K.erase o ⊆ anchors G' (univ \ insert x Q) o := by
        intro u hu
        have hu' := mem_erase.mp hu
        exact mem_anchors.mpr ⟨hKR hu'.2,
          hK.1 (mem_coe.mpr hoK) (mem_coe.mpr hu'.2) (fun e => hu'.1 e.symm)⟩
      have h1 := card_le_card hsub
      have h2 := card_erase_of_mem hoK
      have h3 := hK.2
      have h7 : (anchors G' (univ \ insert x Q) o).card ≤ 7 := ho7
      omega
    · apply g.cliqueFree K
      refine ⟨fun u hu v hv huv => ?_, hK.2⟩
      rcases (hadj u v).mp (hK.1 hu hv huv) with h | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h
      · exact absurd (h ▸ mem_coe.mp hu) hoK
      · exact absurd (h ▸ mem_coe.mp hv) hoK
  obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn_of_le G' hle hRne hdeg' hK')
  exact ext_twin g hQ hx hoQ hox ha₁ ha₂ h12 hb' hb hbb' hxa₁ hxa₂ (hoA a₁ ha₁ hxa₁)
    (hoA a₂ ha₂ hxa₂) hxb' hxb
    (fun u huQ hau => by
      by_cases hux : u = x
      · exact Or.inl hux
      · exact Or.inr (hall a₁ ha₁ hxa₁ u (hF u huQ hux) hau))
    hX φ
    (fun u v hu hv huv => hφ u ((hRmem u).mpr hu) v ((hRmem v).mpr hv) (hle u v huv))
    (fun p hp hbp => by
      have hpo : p ≠ o := fun e => hob (by rw [← e]; exact hbp.symm)
      exact fun e => hφ o ((hRmem o).mpr hoF) p ((hRmem p).mpr hp)
        ((hadj o p).mpr (Or.inr ⟨fun e' => hpo e'.symm, Or.inl ⟨rfl, hp, hbp⟩⟩)) e.symm)

/-! ### Nine vertices miss at least three edges

A set of nine vertices of a minimum-order counterexample is never a clique minus one or two edges.
This is what makes a smaller graph with at most two added edges free of 9-cliques. -/

/-- Two different 8-cliques share at most three vertices. -/
theorem eight_cliques_inter (g : Minimum G) {Q Q' : Finset V} (hQ : G.IsNClique 8 Q)
    (hQ' : G.IsNClique 8 Q') (hne : Q ≠ Q') : (Q ∩ Q').card ≤ 3 := by
  obtain ⟨x, hxQ', hxQ⟩ : ∃ x ∈ Q', x ∉ Q := by
    by_contra h
    push Not at h
    have c1 := hQ.2
    have c2 := hQ'.2
    exact hne (eq_of_subset_of_card_le h (by omega)).symm
  have hsub : Q ∩ Q' ⊆ Q.filter fun q => G.Adj x q := by
    intro y hy
    have hy' := mem_inter.mp hy
    exact mem_filter.mpr ⟨hy'.1, hQ'.1 (mem_coe.mpr hxQ') (mem_coe.mpr hy'.2)
      (fun e => hxQ (by rw [e]; exact hy'.1))⟩
  exact (card_le_card hsub).trans (le_three_of_eight g hQ hxQ)

/-- A colour different from `α` and missing from the images of two sets with at most six elements
together. -/
theorem exists_colour_ne (φ : V → Fin 8) (P₁ P₂ : Finset V) (h : P₁.card + P₂.card ≤ 6)
    (α : Fin 8) : ∃ s : Fin 8, s ≠ α ∧ (∀ v ∈ P₁, φ v ≠ s) ∧ ∀ v ∈ P₂, φ v ≠ s := by
  by_contra hcon
  push Not at hcon
  have hall : (univ : Finset (Fin 8)) ⊆ insert α ((P₁ ∪ P₂).image φ) := by
    intro s _
    by_contra hs
    have hsα : s ≠ α := fun e => hs (by rw [e]; exact mem_insert_self _ _)
    obtain ⟨v, hv, e⟩ := hcon s hsα (fun v hv e => hs (by
      rw [← e]
      exact mem_insert_of_mem (mem_image_of_mem φ (mem_union_left _ hv))))
    exact hs (by
      rw [← e]
      exact mem_insert_of_mem (mem_image_of_mem φ (mem_union_right _ hv)))
  have h1 := card_le_card hall
  have h2 := card_insert_le α ((P₁ ∪ P₂).image φ)
  have h3 := card_image_le (s := P₁ ∪ P₂) (f := φ)
  have h4 := card_union_le P₁ P₂
  rw [card_univ, Fintype.card_fin] at h1
  omega

/-- Neighbours outside a 9-set `K` of a vertex of `K` adjacent to all of `K` except the set `T`. -/
theorem out_le (hdeg : ∀ v, G.degree v ≤ 9) {K T : Finset V} (hK : K.card = 9) {v : V}
    (hv : v ∈ K) (h : ∀ a ∈ K.erase v, G.Adj v a ∨ a ∈ T) :
    (G.neighborFinset v \ K).card ≤ 1 + T.card := by
  have hsub : ((K.erase v) \ T) ∪ (G.neighborFinset v \ K) ⊆ G.neighborFinset v := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · rw [SimpleGraph.mem_neighborFinset]
      rcases h a (mem_sdiff.mp ha).1 with h' | h'
      · exact h'
      · exact absurd h' (mem_sdiff.mp ha).2
    · exact (mem_sdiff.mp ha).1
  have hdisj : Disjoint ((K.erase v) \ T) (G.neighborFinset v \ K) := by
    rw [disjoint_left]
    intro a ha ha'
    exact (mem_sdiff.mp ha').2 (mem_erase.mp (mem_sdiff.mp ha).1).2
  have h1 := card_le_card hsub
  rw [card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := le_card_sdiff T (K.erase v)
  have h3 := card_erase_of_mem hv
  have h4 := hdeg v
  omega

/-- **Nine vertices, a clique minus edges at one vertex `v`** (at most two of them). -/
theorem nine_star (g : Minimum G) {K : Finset V} (hK : K.card = 9) {v t₁ t₂ : V} (hv : v ∈ K)
    (hadj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b ∨ (a = v ∧ b = t₁) ∨ (a = t₁ ∧ b = v) ∨
      (a = v ∧ b = t₂) ∨ (a = t₂ ∧ b = v)) : False := by
  have hQ' : G.IsNClique 8 (K.erase v) := by
    refine ⟨fun a ha b hb hab => ?_, ?_⟩
    · have ha' := mem_erase.mp (mem_coe.mp ha)
      have hb' := mem_erase.mp (mem_coe.mp hb)
      rcases hadj a ha'.2 b hb'.2 hab with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd h ha'.1
      · exact absurd h hb'.1
      · exact absurd h ha'.1
      · exact absurd h hb'.1
    · have e := card_erase_of_mem hv
      omega
  have h3 := le_three_of_eight g hQ' (notMem_erase v K)
  have hsub : ((K.erase v).erase t₁).erase t₂ ⊆ (K.erase v).filter fun q => G.Adj v q := by
    intro a ha
    have h1 := mem_erase.mp ha
    have h2 := mem_erase.mp h1.2
    have h2' := mem_erase.mp h2.2
    refine mem_filter.mpr ⟨h2.2, ?_⟩
    rcases hadj v hv a h2'.2 (fun e => h2'.1 e.symm) with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h h2.1
    · exact absurd h h2'.1
    · exact absurd h h1.1
    · exact absurd h h2'.1
  have h4 := card_le_card hsub
  have h5 := pred_card_le_card_erase (s := (K.erase v).erase t₁) (a := t₂)
  have h6 := pred_card_le_card_erase (s := K.erase v) (a := t₁)
  have h7 := card_erase_of_mem hv
  omega

/-- **Nine vertices, a clique minus two disjoint edges** (`K₅ ∨ C₄`).  Colour the rest; the two
non-adjacent pairs take one colour each; the other five vertices keep at least five colours. -/
theorem two_pairs (g : Minimum G) {K : Finset V} (hK : K.card = 9) {v₁ w₁ v₂ w₂ : V}
    (hv₁ : v₁ ∈ K) (hw₁ : w₁ ∈ K) (hv₂ : v₂ ∈ K) (hw₂ : w₂ ∈ K)
    (n₁ : ¬ G.Adj v₁ w₁) (n₂ : ¬ G.Adj v₂ w₂)
    (d₁ : v₁ ≠ w₁) (d₂ : v₂ ≠ w₂) (d₃ : v₁ ≠ v₂) (d₄ : v₁ ≠ w₂) (d₅ : w₁ ≠ v₂) (d₆ : w₁ ≠ w₂)
    (hadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v ∨ (u = v₁ ∧ v = w₁) ∨ (u = w₁ ∧ v = v₁) ∨
      (u = v₂ ∧ v = w₂) ∨ (u = w₂ ∧ v = v₂)) : False := by
  have pv : ∀ v t, v ∈ K → (∀ a ∈ K.erase v, G.Adj v a ∨ a = t) →
      (G.neighborFinset v \ K).card ≤ 2 := by
    intro v t hv h
    have h' := out_le g.degree_le (T := {t}) hK hv (fun a ha => (h a ha).imp id mem_singleton.mpr)
    rw [card_singleton] at h'
    omega
  have o1 := pv v₁ w₁ hv₁ (fun a ha => by
    rcases hadj v₁ hv₁ a (mem_erase.mp ha).2 (fun e => (mem_erase.mp ha).1 e.symm) with
      h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h d₁
    · exact absurd h d₃
    · exact absurd h d₄)
  have o2 := pv w₁ v₁ hw₁ (fun a ha => by
    rcases hadj w₁ hw₁ a (mem_erase.mp ha).2 (fun e => (mem_erase.mp ha).1 e.symm) with
      h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact absurd h d₁.symm
    · exact Or.inr h
    · exact absurd h d₅
    · exact absurd h d₆)
  have o3 := pv v₂ w₂ hv₂ (fun a ha => by
    rcases hadj v₂ hv₂ a (mem_erase.mp ha).2 (fun e => (mem_erase.mp ha).1 e.symm) with
      h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact absurd h d₃.symm
    · exact absurd h d₅.symm
    · exact Or.inr h
    · exact absurd h d₂)
  have o4 := pv w₂ v₂ hw₂ (fun a ha => by
    rcases hadj w₂ hw₂ a (mem_erase.mp ha).2 (fun e => (mem_erase.mp ha).1 e.symm) with
      h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h d₄.symm
    · exact absurd h d₆.symm
    · exact absurd h d₂.symm
    · exact Or.inr h)
  have hRmem : ∀ v, v ∈ univ \ K ↔ v ∉ K := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and]
  have hRne : univ \ K ≠ univ := by
    intro h
    have h' : v₁ ∈ univ \ K := by rw [h]; exact mem_univ _
    exact (hRmem v₁).mp h' hv₁
  obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn hRne)
  obtain ⟨α, hα1, hα2⟩ := exists_colour φ (G.neighborFinset v₁ \ K) (G.neighborFinset w₁ \ K)
    (by omega)
  obtain ⟨β, hβα, hβ1, hβ2⟩ := exists_colour_ne φ (G.neighborFinset v₂ \ K)
    (G.neighborFinset w₂ \ K) (by omega) α
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset V, ∀ z, z ∈ Zs ↔ z ∈ K ∧ z ≠ v₁ ∧ z ≠ w₁ ∧ z ≠ v₂ ∧ z ≠ w₂ :=
    ⟨K.filter fun z => z ≠ v₁ ∧ z ≠ w₁ ∧ z ≠ v₂ ∧ z ≠ w₂, fun z => mem_filter⟩
  have hZ5 : Zs.card ≤ 5 := by
    have hsub : Zs ⊆ (((K.erase v₁).erase w₁).erase v₂).erase w₂ := by
      intro z hz
      obtain ⟨hzK, z1, z2, z3, z4⟩ := (hZs z).mp hz
      exact mem_erase.mpr ⟨z4, mem_erase.mpr ⟨z3, mem_erase.mpr ⟨z2, mem_erase.mpr ⟨z1, hzK⟩⟩⟩⟩
    have h1 := card_le_card hsub
    have e1 := card_erase_of_mem hv₁
    have e2 := card_erase_of_mem (mem_erase.mpr ⟨d₁.symm, hw₁⟩ : w₁ ∈ K.erase v₁)
    have e3 := card_erase_of_mem
      (mem_erase.mpr ⟨d₅.symm, mem_erase.mpr ⟨d₃.symm, hv₂⟩⟩ : v₂ ∈ (K.erase v₁).erase w₁)
    have e4 := card_erase_of_mem
      (mem_erase.mpr ⟨d₂.symm, mem_erase.mpr ⟨d₆.symm, mem_erase.mpr ⟨d₄.symm, hw₂⟩⟩⟩ :
        w₂ ∈ ((K.erase v₁).erase w₁).erase v₂)
    omega
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ : ∃ ψ : V → Fin 8, (∀ u, (u = v₁ ∨ u = w₁) → ψ u = α) ∧
      (∀ u, (u = v₂ ∨ u = w₂) → ψ u = β) ∧ (∀ u, u ∉ K → ψ u = φ u) := by
    refine ⟨fun u => if u = v₁ ∨ u = w₁ then α else if u = v₂ ∨ u = w₂ then β else φ u,
      fun u hu => if_pos hu, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 : ¬ (u = v₁ ∨ u = w₁) := by
        rintro (h | h) <;> rcases hu with h' | h'
        · exact d₃ (h.symm.trans h')
        · exact d₄ (h.symm.trans h')
        · exact d₅ (h.symm.trans h')
        · exact d₆ (h.symm.trans h')
      show (if u = v₁ ∨ u = w₁ then α else if u = v₂ ∨ u = w₂ then β else φ u) = β
      rw [if_neg h1, if_pos hu]
    · have h1 : ¬ (u = v₁ ∨ u = w₁) := by
        rintro (h | h)
        · exact hu (by rw [h]; exact hv₁)
        · exact hu (by rw [h]; exact hw₁)
      have h2 : ¬ (u = v₂ ∨ u = w₂) := by
        rintro (h | h)
        · exact hu (by rw [h]; exact hv₂)
        · exact hu (by rw [h]; exact hw₂)
      show (if u = v₁ ∨ u = w₁ then α else if u = v₂ ∨ u = w₂ then β else φ u) = φ u
      rw [if_neg h1, if_neg h2]
  have hcls : ∀ u, u ∉ Zs → (u = v₁ ∨ u = w₁) ∨ (u = v₂ ∨ u = w₂) ∨ u ∉ K := by
    intro u hu
    by_cases h1 : u = v₁ ∨ u = w₁
    · exact Or.inl h1
    · by_cases h2 : u = v₂ ∨ u = w₂
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr (fun hK' => hu ((hZs u).mpr ⟨hK', ?_⟩)))
        push Not at h1 h2
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have nA : ∀ u v, (u = v₁ ∨ u = w₁) → (v = v₁ ∨ v = w₁) → ¬ G.Adj u v := by
    rintro u v (h | h) (h' | h') huv
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
    · rw [h, h'] at huv
      exact n₁ huv
    · rw [h, h'] at huv
      exact n₁ huv.symm
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
  have nB : ∀ u v, (u = v₂ ∨ u = w₂) → (v = v₂ ∨ v = w₂) → ¬ G.Adj u v := by
    rintro u v (h | h) (h' | h') huv
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
    · rw [h, h'] at huv
      exact n₂ huv
    · rw [h, h'] at huv
      exact n₂ huv.symm
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
  have hA : ∀ u v, (u = v₁ ∨ u = w₁) → v ∉ K → G.Adj u v → φ v ≠ α := by
    rintro u v (h | h) hvK huv
    · rw [h] at huv
      exact hα1 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
    · rw [h] at huv
      exact hα2 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
  have hB : ∀ u v, (u = v₂ ∨ u = w₂) → v ∉ K → G.Adj u v → φ v ≠ β := by
    rintro u v (h | h) hvK huv
    · rw [h] at huv
      exact hβ1 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
    · rw [h] at huv
      exact hβ2 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
  have hψ : ∀ u v, u ∉ Zs → v ∉ Zs → G.Adj u v → ψ u ≠ ψ v := by
    intro u v hu hv huv
    rcases hcls u hu with cu | cu | cu <;> rcases hcls v hv with cv | cv | cv
    · exact (nA u v cu cv huv).elim
    · rw [hψ1 u cu, hψ2 v cv]
      exact fun e => hβα e.symm
    · rw [hψ1 u cu, hψ3 v cv]
      exact fun e => hA u v cu cv huv e.symm
    · rw [hψ2 u cu, hψ1 v cv]
      exact hβα
    · exact (nB u v cu cv huv).elim
    · rw [hψ2 u cu, hψ3 v cv]
      exact fun e => hB u v cu cv huv e.symm
    · rw [hψ3 u cu, hψ1 v cv]
      exact hA v u cv cu huv.symm
    · rw [hψ3 u cu, hψ2 v cv]
      exact hB v u cv cu huv.symm
    · rw [hψ3 u cu, hψ3 v cv]
      exact hφ u ((hRmem u).mpr cu) v ((hRmem v).mpr cv) huv
  obtain ⟨S, hSZ, hlt⟩ := Attach.exists_hall_violator Zs ψ hψ g.not_colorable
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  obtain ⟨q0, hq0⟩ := hSpos
  have hq0Z := (hZs q0).mp (hSZ hq0)
  have hsub : Attach.seen G Zs ψ q0 ⊆
      insert α (insert β ((G.neighborFinset q0 \ K).image φ)) := by
    intro c hc
    obtain ⟨y, hyZ, hqy, hcy⟩ := Attach.mem_seen.mp hc
    rcases hcls y hyZ with cy | cy | cy
    · rw [← hcy, hψ1 y cy]
      exact mem_insert_self _ _
    · rw [← hcy, hψ2 y cy]
      exact mem_insert_of_mem (mem_insert_self _ _)
    · rw [← hcy, hψ3 y cy]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem φ (mem_sdiff.mpr
        ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hqy, cy⟩)))
  have hz1 : (G.neighborFinset q0 \ K).card ≤ 1 := by
    have h := out_le g.degree_le (T := ∅) hK hq0Z.1 (fun a ha => by
      rcases hadj q0 hq0Z.1 a (mem_erase.mp ha).2 (fun e => (mem_erase.mp ha).1 e.symm) with
        h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact absurd h hq0Z.2.1
      · exact absurd h hq0Z.2.2.1
      · exact absurd h hq0Z.2.2.2.1
      · exact absurd h hq0Z.2.2.2.2)
    rw [card_empty] at h
    omega
  have h1 := card_le_card hsub
  have h2 := card_insert_le α (insert β ((G.neighborFinset q0 \ K).image φ))
  have h3 := card_insert_le β ((G.neighborFinset q0 \ K).image φ)
  have h4 := card_image_le (s := G.neighborFinset q0 \ K) (f := φ)
  have hU' : ((Attach.seen G Zs ψ q0)ᶜ).card ≤ (S.biUnion fun q => (Attach.seen G Zs ψ q)ᶜ).card :=
    card_le_card (subset_biUnion_of_mem (fun q => (Attach.seen G Zs ψ q)ᶜ) hq0)
  have h5 : ((Attach.seen G Zs ψ q0)ᶜ).card = 8 - (Attach.seen G Zs ψ q0).card := by
    rw [card_compl, Fintype.card_fin]
  have h6 := card_le_card hSZ
  omega

/-- **Nine vertices miss at least three edges.**  In a minimum-order counterexample no set of nine
vertices is a clique minus at most two edges `p₁q₁`, `p₂q₂`. -/
theorem nine_two (g : Minimum G) {K : Finset V} (hK : K.card = 9) {p₁ q₁ p₂ q₂ : V}
    (hp₁ : p₁ ∈ K) (hq₁ : q₁ ∈ K) (hp₂ : p₂ ∈ K) (hq₂ : q₂ ∈ K)
    (hadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v ∨ (u = p₁ ∧ v = q₁) ∨ (u = q₁ ∧ v = p₁) ∨
      (u = p₂ ∧ v = q₂) ∨ (u = q₂ ∧ v = p₂)) : False := by
  -- the first pair is not a missing edge: only the second pair can be missing
  by_cases c1 : G.Adj p₁ q₁ ∨ p₁ = q₁
  · refine nine_star g hK (v := p₂) (t₁ := q₂) (t₂ := q₂) hp₂ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
    · exact Or.inl h
    · rcases c1 with c | c
      · exact Or.inl (by rw [h, h']; exact c)
      · exact absurd (h.trans (c.trans h'.symm)) hab
    · rcases c1 with c | c
      · exact Or.inl (by rw [h, h']; exact c.symm)
      · exact absurd (h.trans (c.symm.trans h'.symm)) hab
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases c2 : G.Adj p₂ q₂ ∨ p₂ = q₂
  · refine nine_star g hK (v := p₁) (t₁ := q₁) (t₂ := q₁) hp₁ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases c2 with c | c
      · exact Or.inl (by rw [h, h']; exact c)
      · exact absurd (h.trans (c.trans h'.symm)) hab
    · rcases c2 with c | c
      · exact Or.inl (by rw [h, h']; exact c.symm)
      · exact absurd (h.trans (c.symm.trans h'.symm)) hab
  push Not at c1 c2
  -- the two pairs share a vertex
  by_cases e1 : p₁ = p₂
  · refine nine_star g hK (v := p₁) (t₁ := q₁) (t₂ := q₂) hp₁ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.trans e1.symm, h'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'.trans e1.symm⟩)))
  by_cases e2 : p₁ = q₂
  · refine nine_star g hK (v := p₁) (t₁ := q₁) (t₂ := p₂) hp₁ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'.trans e2.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.trans e2.symm, h'⟩)))
  by_cases e3 : q₁ = p₂
  · refine nine_star g hK (v := q₁) (t₁ := p₁) (t₂ := q₂) hq₁ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.trans e3.symm, h'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'.trans e3.symm⟩)))
  by_cases e4 : q₁ = q₂
  · refine nine_star g hK (v := q₁) (t₁ := p₁) (t₂ := p₂) hq₁ (fun a ha b hb hab => ?_)
    rcases hadj a ha b hb hab with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'.trans e4.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.trans e4.symm, h'⟩)))
  exact two_pairs g hK hp₁ hq₁ hp₂ hq₂ c1.1 c2.1 c1.2 c2.2 e1 e2 e3 e4 hadj

/-! ### A vertex outside an 8-clique sees at most one of its vertices

Corollary 2.11 of Cranston and Rabern at `k = 9`, for a minimum-order counterexample.  The proof here
adds at most four edges to `G - Q`: a vertex `x` with two neighbours `a`, `b` in `Q` has two spare
places, so it can be joined to both outside neighbours of some `q ∈ Q` it does not see; then the
colour of `x` is not seen by `q`.  The same is done for the other vertex seen by `a` and `b`, if there
is one; otherwise the other neighbours of `a` and `b` are joined to each other. -/

/-- Degree in a set `R` after edges are added: a vertex that gains at most two neighbours and has two
neighbours outside `R`. -/
theorem degIn_gain_two (hdeg : ∀ v, G.degree v ≤ 9) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    {R : Finset V} {v z₁ z₂ q₁ q₂ : V} (h₁ : G.Adj v q₁) (h₂ : G.Adj v q₂) (hne : q₁ ≠ q₂)
    (hq₁ : q₁ ∉ R) (hq₂ : q₂ ∉ R)
    (hall : ∀ u, G'.Adj v u → G.Adj v u ∨ u = z₁ ∨ u = z₂) : degIn G' R v ≤ 9 := by
  have hsub : anchors G' R v ⊆
      insert z₁ (insert z₂ (((G.neighborFinset v).erase q₁).erase q₂)) := by
    intro u hu
    obtain ⟨huR, hvu⟩ := mem_anchors.mp hu
    rcases hall u hvu with h | h | h
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨fun e => ?_,
        mem_erase.mpr ⟨fun e => ?_, ?_⟩⟩))
      · rw [e] at huR
        exact hq₂ huR
      · rw [e] at huR
        exact hq₁ huR
      · rw [SimpleGraph.mem_neighborFinset]
        exact h
    · rw [h]
      exact mem_insert_self _ _
    · rw [h]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have h1 := card_le_card hsub
  have h2 := card_insert_le z₁ (insert z₂ (((G.neighborFinset v).erase q₁).erase q₂))
  have h3 := card_insert_le z₂ (((G.neighborFinset v).erase q₁).erase q₂)
  have hm1 : q₁ ∈ G.neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset]
    exact h₁
  have hm2 : q₂ ∈ (G.neighborFinset v).erase q₁ := by
    refine mem_erase.mpr ⟨hne.symm, ?_⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact h₂
  have h4 := card_erase_of_mem hm1
  have h5 := card_erase_of_mem hm2
  have h6 := hdeg v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h6
  show (anchors G' R v).card ≤ 9
  omega

/-- The neighbours outside an 8-clique of one of its vertices, when two of them are known. -/
theorem out_only (hdeg : ∀ v, G.degree v ≤ 9) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q u₁ u₂ : V}
    (hq : q ∈ Q) (h₁ : u₁ ∉ Q) (h₂ : u₂ ∉ Q) (hne : u₁ ≠ u₂) (a₁ : G.Adj q u₁) (a₂ : G.Adj q u₂)
    {u : V} (hu : u ∉ Q) (hqu : G.Adj q u) : u = u₁ ∨ u = u₂ := by
  by_contra hcon
  push Not at hcon
  have hsub : insert u (insert u₁ ({u₂} : Finset V)) ⊆ univ.filter fun x => x ∉ Q ∧ G.Adj q x := by
    intro t ht
    rcases mem_insert.mp ht with h | ht
    · rw [h]
      exact mem_filter.mpr ⟨mem_univ _, hu, hqu⟩
    rcases mem_insert.mp ht with h | ht
    · rw [h]
      exact mem_filter.mpr ⟨mem_univ _, h₁, a₁⟩
    · rw [mem_singleton.mp ht]
      exact mem_filter.mpr ⟨mem_univ _, h₂, a₂⟩
  have c1 : (insert u₁ ({u₂} : Finset V)).card = 2 := card_pair hne
  have c2 : (insert u (insert u₁ ({u₂} : Finset V))).card =
      (insert u₁ ({u₂} : Finset V)).card + 1 :=
    card_insert_of_notMem (fun h => by
      rcases mem_insert.mp h with h | h
      · exact hcon.1 h
      · exact hcon.2 (mem_singleton.mp h))
  have c3 := card_le_card hsub
  have c4 := out_card_le hdeg hQ hq
  omega

/-- **Nine vertices, a clique minus at most two edges at one vertex `c`**, the missing neighbours
lying in a set `Y` of at most two vertices. -/
theorem nine_star_set (g : Minimum G) {K Y : Finset V} (hK : K.card = 9) (hY : Y.card ≤ 2) {c : V}
    (hc : c ∈ K)
    (hadj : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v ∨ (u = c ∧ v ∈ Y) ∨ (v = c ∧ u ∈ Y)) : False := by
  have hQ' : G.IsNClique 8 (K.erase c) := by
    refine ⟨fun a ha b hb hab => ?_, ?_⟩
    · have ha' := mem_erase.mp (mem_coe.mp ha)
      have hb' := mem_erase.mp (mem_coe.mp hb)
      rcases hadj a ha'.2 b hb'.2 hab with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h ha'.1
      · exact absurd h hb'.1
    · have e := card_erase_of_mem hc
      omega
  have h3 := le_three_of_eight g hQ' (notMem_erase c K)
  have hsub : (K.erase c) \ Y ⊆ (K.erase c).filter fun q => G.Adj c q := by
    intro a ha
    have h1 := mem_sdiff.mp ha
    have h2 := mem_erase.mp h1.1
    refine mem_filter.mpr ⟨h1.1, ?_⟩
    rcases hadj c hc a h2.2 (fun e => h2.1 e.symm) with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h1.2
    · exact absurd h h2.1
  have h4 := card_le_card hsub
  have h5 := le_card_sdiff Y (K.erase c)
  have h6 := card_erase_of_mem hc
  omega

/-- **Nine vertices: a 7-clique `Z` and two adjacent vertices `x`, `w`, each missing at most two
vertices of `Z`, where `x` misses `y` and `w` misses a different vertex `y'`.**  Colour the rest;
`x`, `y` take one colour and `w`, `y'` another; Hall's condition holds on the other five vertices,
because at most two of them miss `x` or `w` and those keep three colours. -/
theorem nine_split (g : Minimum G) {Z : Finset V} (hZ : G.IsNClique 7 Z) {x w y y' : V}
    (hx : x ∉ Z) (hw : w ∉ Z) (hxw : G.Adj x w) (hy : y ∈ Z) (hy' : y' ∈ Z) (hyy : y ≠ y')
    (nxy : ¬ G.Adj x y) (nwy : ¬ G.Adj w y')
    (cx : (Z.filter fun z => ¬ G.Adj x z).card ≤ 2)
    (cw : (Z.filter fun z => ¬ G.Adj w z).card ≤ 2) : False := by
  have hxw' : x ≠ w := G.ne_of_adj hxw
  have hxy' : x ≠ y' := fun e => hx (by rw [e]; exact hy')
  have hwy : w ≠ y := fun e => hw (by rw [e]; exact hy)
  obtain ⟨K, hKm, hK⟩ : ∃ K : Finset V, (∀ v, v ∈ K ↔ v = x ∨ v = w ∨ v ∈ Z) ∧ K.card = 9 := by
    refine ⟨insert x (insert w Z), fun v => by simp only [mem_insert], ?_⟩
    rw [card_insert_of_notMem (fun h => by
      rcases mem_insert.mp h with h | h
      · exact hxw' h
      · exact hx h), card_insert_of_notMem hw, hZ.2]
  have hxK : x ∈ K := (hKm x).mpr (Or.inl rfl)
  have hwK : w ∈ K := (hKm w).mpr (Or.inr (Or.inl rfl))
  have hZK : ∀ z ∈ Z, z ∈ K := fun z hz => (hKm z).mpr (Or.inr (Or.inr hz))
  have hZadj : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → G.Adj a b := fun a ha b hb hab =>
    hZ.1 (mem_coe.mpr ha) (mem_coe.mpr hb) hab
  -- neighbours outside `K`
  have ox : (G.neighborFinset x \ K).card ≤ 3 := by
    have h := out_le g.degree_le (T := Z.filter fun z => ¬ G.Adj x z) hK hxK (fun a ha => by
      rcases (hKm a).mp (mem_erase.mp ha).2 with h | h | h
      · exact absurd h (mem_erase.mp ha).1
      · rw [h]
        exact Or.inl hxw
      · by_cases hxa : G.Adj x a
        · exact Or.inl hxa
        · exact Or.inr (mem_filter.mpr ⟨h, hxa⟩))
    omega
  have ow : (G.neighborFinset w \ K).card ≤ 3 := by
    have h := out_le g.degree_le (T := Z.filter fun z => ¬ G.Adj w z) hK hwK (fun a ha => by
      rcases (hKm a).mp (mem_erase.mp ha).2 with h | h | h
      · rw [h]
        exact Or.inl hxw.symm
      · exact absurd h (mem_erase.mp ha).1
      · by_cases hwa : G.Adj w a
        · exact Or.inl hwa
        · exact Or.inr (mem_filter.mpr ⟨h, hwa⟩))
    omega
  have oz : ∀ z ∈ Z, (G.neighborFinset z \ K).card ≤ 3 := by
    intro z hz
    have h := out_le g.degree_le (T := {x, w}) hK (hZK z hz) (fun a ha => by
      rcases (hKm a).mp (mem_erase.mp ha).2 with h | h | h
      · exact Or.inr (by rw [h]; exact mem_insert_self _ _)
      · exact Or.inr (by rw [h]; exact mem_insert_of_mem (mem_singleton_self _))
      · exact Or.inl (hZadj z hz a h (fun e => (mem_erase.mp ha).1 e.symm)))
    have h2 : ({x, w} : Finset V).card = 2 := card_pair hxw'
    omega
  have oz1 : ∀ z ∈ Z, G.Adj x z → G.Adj w z → (G.neighborFinset z \ K).card ≤ 1 := by
    intro z hz hxz hwz
    have h := out_le g.degree_le (T := ∅) hK (hZK z hz) (fun a ha => by
      rcases (hKm a).mp (mem_erase.mp ha).2 with h | h | h
      · rw [h]
        exact Or.inl hxz.symm
      · rw [h]
        exact Or.inl hwz.symm
      · exact Or.inl (hZadj z hz a h (fun e => (mem_erase.mp ha).1 e.symm)))
    rw [card_empty] at h
    omega
  have hRmem : ∀ v, v ∈ univ \ K ↔ v ∉ K := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and]
  have hRne : univ \ K ≠ univ := by
    intro h
    have h' : x ∈ univ \ K := by rw [h]; exact mem_univ _
    exact (hRmem x).mp h' hxK
  obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn hRne)
  have oy := oz y hy
  have oy' := oz y' hy'
  obtain ⟨α, hα1, hα2⟩ := exists_colour φ (G.neighborFinset x \ K) (G.neighborFinset y \ K)
    (by omega)
  obtain ⟨β, hβα, hβ1, hβ2⟩ := exists_colour_ne φ (G.neighborFinset w \ K)
    (G.neighborFinset y' \ K) (by omega) α
  obtain ⟨Zs, hZs⟩ : ∃ Zs : Finset V, ∀ z, z ∈ Zs ↔ z ∈ Z ∧ z ≠ y ∧ z ≠ y' :=
    ⟨Z.filter fun z => z ≠ y ∧ z ≠ y', fun z => mem_filter⟩
  have hZ5 : Zs.card ≤ 5 := by
    have hsub : Zs ⊆ (Z.erase y).erase y' := by
      intro z hz
      obtain ⟨hzZ, z1, z2⟩ := (hZs z).mp hz
      exact mem_erase.mpr ⟨z2, mem_erase.mpr ⟨z1, hzZ⟩⟩
    have h1 := card_le_card hsub
    have e1 := card_erase_of_mem hy
    have e2 := card_erase_of_mem (mem_erase.mpr ⟨hyy.symm, hy'⟩ : y' ∈ Z.erase y)
    have e3 := hZ.2
    omega
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ : ∃ ψ : V → Fin 8, (∀ u, (u = x ∨ u = y) → ψ u = α) ∧
      (∀ u, (u = w ∨ u = y') → ψ u = β) ∧ (∀ u, u ∉ K → ψ u = φ u) := by
    refine ⟨fun u => if u = x ∨ u = y then α else if u = w ∨ u = y' then β else φ u,
      fun u hu => if_pos hu, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 : ¬ (u = x ∨ u = y) := by
        rintro (h | h) <;> rcases hu with h' | h'
        · exact hxw' (h.symm.trans h')
        · exact hxy' (h.symm.trans h')
        · exact hwy (h'.symm.trans h)
        · exact hyy (h.symm.trans h')
      show (if u = x ∨ u = y then α else if u = w ∨ u = y' then β else φ u) = β
      rw [if_neg h1, if_pos hu]
    · have h1 : ¬ (u = x ∨ u = y) := by
        rintro (h | h)
        · exact hu (by rw [h]; exact hxK)
        · exact hu (by rw [h]; exact hZK y hy)
      have h2 : ¬ (u = w ∨ u = y') := by
        rintro (h | h)
        · exact hu (by rw [h]; exact hwK)
        · exact hu (by rw [h]; exact hZK y' hy')
      show (if u = x ∨ u = y then α else if u = w ∨ u = y' then β else φ u) = φ u
      rw [if_neg h1, if_neg h2]
  have hcls : ∀ u, u ∉ Zs → (u = x ∨ u = y) ∨ (u = w ∨ u = y') ∨ u ∉ K := by
    intro u hu
    by_cases h1 : u = x ∨ u = y
    · exact Or.inl h1
    · by_cases h2 : u = w ∨ u = y'
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr (fun hK' => hu ((hZs u).mpr ?_)))
        push Not at h1 h2
        rcases (hKm u).mp hK' with h | h | h
        · exact absurd h h1.1
        · exact absurd h h2.1
        · exact ⟨h, h1.2, h2.2⟩
  have nA : ∀ u v, (u = x ∨ u = y) → (v = x ∨ v = y) → ¬ G.Adj u v := by
    rintro u v (h | h) (h' | h') huv
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
    · rw [h, h'] at huv
      exact nxy huv
    · rw [h, h'] at huv
      exact nxy huv.symm
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
  have nB : ∀ u v, (u = w ∨ u = y') → (v = w ∨ v = y') → ¬ G.Adj u v := by
    rintro u v (h | h) (h' | h') huv
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
    · rw [h, h'] at huv
      exact nwy huv
    · rw [h, h'] at huv
      exact nwy huv.symm
    · rw [h, h'] at huv
      exact G.ne_of_adj huv rfl
  have hA : ∀ u v, (u = x ∨ u = y) → v ∉ K → G.Adj u v → φ v ≠ α := by
    rintro u v (h | h) hvK huv
    · rw [h] at huv
      exact hα1 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
    · rw [h] at huv
      exact hα2 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
  have hB : ∀ u v, (u = w ∨ u = y') → v ∉ K → G.Adj u v → φ v ≠ β := by
    rintro u v (h | h) hvK huv
    · rw [h] at huv
      exact hβ1 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
    · rw [h] at huv
      exact hβ2 v (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact huv, hvK⟩)
  have hψ : ∀ u v, u ∉ Zs → v ∉ Zs → G.Adj u v → ψ u ≠ ψ v := by
    intro u v hu hv huv
    rcases hcls u hu with cu | cu | cu <;> rcases hcls v hv with cv | cv | cv
    · exact (nA u v cu cv huv).elim
    · rw [hψ1 u cu, hψ2 v cv]
      exact fun e => hβα e.symm
    · rw [hψ1 u cu, hψ3 v cv]
      exact fun e => hA u v cu cv huv e.symm
    · rw [hψ2 u cu, hψ1 v cv]
      exact hβα
    · exact (nB u v cu cv huv).elim
    · rw [hψ2 u cu, hψ3 v cv]
      exact fun e => hB u v cu cv huv e.symm
    · rw [hψ3 u cu, hψ1 v cv]
      exact hA v u cv cu huv.symm
    · rw [hψ3 u cu, hψ2 v cv]
      exact hB v u cv cu huv.symm
    · rw [hψ3 u cu, hψ3 v cv]
      exact hφ u ((hRmem u).mpr cu) v ((hRmem v).mpr cv) huv
  -- the list of a vertex of `Zs` has at least `6 -` (its neighbours outside `K`) colours
  have hlist : ∀ q ∈ Zs,
      6 ≤ ((Attach.seen G Zs ψ q)ᶜ).card + (G.neighborFinset q \ K).card := by
    intro q hq
    have hsub : Attach.seen G Zs ψ q ⊆
        insert α (insert β ((G.neighborFinset q \ K).image φ)) := by
      intro c hc
      obtain ⟨t, htZ, hqt, hct⟩ := Attach.mem_seen.mp hc
      rcases hcls t htZ with ct | ct | ct
      · rw [← hct, hψ1 t ct]
        exact mem_insert_self _ _
      · rw [← hct, hψ2 t ct]
        exact mem_insert_of_mem (mem_insert_self _ _)
      · rw [← hct, hψ3 t ct]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem φ (mem_sdiff.mpr
          ⟨by rw [SimpleGraph.mem_neighborFinset]; exact hqt, ct⟩)))
    have h1 := card_le_card hsub
    have h2 := card_insert_le α (insert β ((G.neighborFinset q \ K).image φ))
    have h3 := card_insert_le β ((G.neighborFinset q \ K).image φ)
    have h4 := card_image_le (s := G.neighborFinset q \ K) (f := φ)
    have h5 : ((Attach.seen G Zs ψ q)ᶜ).card = 8 - (Attach.seen G Zs ψ q).card := by
      rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨S, hSZ, hlt⟩ := Attach.exists_hall_violator Zs ψ hψ g.not_colorable
  have hSpos : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hlt
  have hU : ∀ q ∈ S, ((Attach.seen G Zs ψ q)ᶜ).card ≤
      (S.biUnion fun q => (Attach.seen G Zs ψ q)ᶜ).card := fun q hq =>
    card_le_card (subset_biUnion_of_mem (fun q => (Attach.seen G Zs ψ q)ᶜ) hq)
  have hS5 := card_le_card hSZ
  -- every vertex of `S` misses `x` or `w`
  have hlow : S ⊆ ((Z.filter fun z => ¬ G.Adj x z).erase y) ∪
      ((Z.filter fun z => ¬ G.Adj w z).erase y') := by
    intro q hq
    obtain ⟨hqZ, hqy, hqy'⟩ := (hZs q).mp (hSZ hq)
    by_cases hxq : G.Adj x q
    · by_cases hwq : G.Adj w q
      · exfalso
        have h1 := hlist q (hSZ hq)
        have h2 := oz1 q hqZ hxq hwq
        have h3 := hU q hq
        omega
      · exact mem_union_right _ (mem_erase.mpr ⟨hqy', mem_filter.mpr ⟨hqZ, hwq⟩⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨hqy, mem_filter.mpr ⟨hqZ, hxq⟩⟩)
  have hS2 : S.card ≤ 2 := by
    have h1 := card_le_card hlow
    have h2 := card_union_le ((Z.filter fun z => ¬ G.Adj x z).erase y)
      ((Z.filter fun z => ¬ G.Adj w z).erase y')
    have h3 := card_erase_of_mem
      (mem_filter.mpr ⟨hy, nxy⟩ : y ∈ Z.filter fun z => ¬ G.Adj x z)
    have h4 := card_erase_of_mem
      (mem_filter.mpr ⟨hy', nwy⟩ : y' ∈ Z.filter fun z => ¬ G.Adj w z)
    omega
  obtain ⟨q0, hq0⟩ := hSpos
  have h1 := hlist q0 (hSZ hq0)
  have h2 := oz q0 ((hZs q0).mp (hSZ hq0)).1
  have h3 := hU q0 hq0
  omega

/-- **Two stars.**  `Q` is an 8-clique.  Join `x` to every vertex of `Y₁` and `p` to every vertex of
`Y₂`, where the vertices of `Y₁` are outside neighbours of `q₁ ∈ Q`, those of `Y₂` are outside
neighbours of `q₂ ∈ Q`, and `x`, `p` have at least as many neighbours in `Q` as they gain.  The graph
`G - Q` with these edges added has an 8-colouring.  (With `Y₂` empty, `p` plays no role.) -/
theorem two_stars (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x p q₁ q₂ : V}
    {Y₁ Y₂ : Finset V} (hx : x ∉ Q)
    (hY₁ : ∀ y ∈ Y₁, y ∉ Q ∧ y ≠ x ∧ y ≠ p)
    (hY₂ : ∀ y ∈ Y₂, y ∉ Q ∧ y ≠ x ∧ y ≠ p ∧ p ∉ Q ∧ p ≠ x)
    (c₁ : Y₁.card ≤ 2) (c₂ : Y₂.card ≤ 2)
    (dx : Y₁.card ≤ (Q.filter fun q => G.Adj x q).card)
    (dp : Y₂.card ≤ (Q.filter fun q => G.Adj p q).card)
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq12 : q₁ ≠ q₂)
    (hYq₁ : ∀ y ∈ Y₁, G.Adj y q₁) (hYq₂ : ∀ y ∈ Y₂, G.Adj y q₂) :
    ∃ φ : V → Fin 8, (∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v) ∧
      (∀ y ∈ Y₁, φ x ≠ φ y) ∧ ∀ y ∈ Y₂, φ p ≠ φ y := by
  obtain ⟨G', hadj⟩ : ∃ G' : SimpleGraph V, ∀ u v, G'.Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧
      (((u = x ∧ v ∈ Y₁) ∨ (u = p ∧ v ∈ Y₂)) ∨ ((v = x ∧ u ∈ Y₁) ∨ (v = p ∧ u ∈ Y₂)))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun u v => (u = x ∧ v ∈ Y₁) ∨ (u = p ∧ v ∈ Y₂)),
      fun u v => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  haveI : DecidableRel G'.Adj := Classical.decRel _
  have hle : ∀ u v, G.Adj u v → G'.Adj u v := fun u v h => (hadj u v).mpr (Or.inl h)
  have hnew : ∀ u v, G'.Adj u v → G.Adj u v ∨ (u = x ∧ v ∈ Y₁) ∨ (v = x ∧ u ∈ Y₁) ∨
      (u = p ∧ v ∈ Y₂) ∨ (v = p ∧ u ∈ Y₂) := by
    intro u v h
    rcases (hadj u v).mp h with h | ⟨-, (h | h) | (h | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hRmem : ∀ v, v ∈ univ \ Q ↔ v ∉ Q := by
    intro v
    simp only [mem_sdiff, mem_univ, true_and]
  have hRne : univ \ Q ≠ univ := by
    intro h
    have h' : q₁ ∈ univ \ Q := by rw [h]; exact mem_univ _
    exact (hRmem q₁).mp h' hq₁
  have hQR : ∀ q ∈ Q, q ∉ univ \ Q := fun q hq h => (hRmem q).mp h hq
  -- a vertex that gains only the set `Y` and has at least `|Y|` neighbours in `Q`
  have hcentre : ∀ (c : V) (Y : Finset V), Y.card ≤ (Q.filter fun q => G.Adj c q).card →
      (∀ u, G'.Adj c u → G.Adj c u ∨ u ∈ Y) → degIn G' (univ \ Q) c ≤ 9 := by
    intro c Y hcard hall
    have hsub : anchors G' (univ \ Q) c ⊆
        (G.neighborFinset c \ (Q.filter fun q => G.Adj c q)) ∪ Y := by
      intro u hu
      obtain ⟨huR, hcu⟩ := mem_anchors.mp hu
      rcases hall u hcu with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h,
          fun h' => (hRmem u).mp huR (mem_filter.mp h').1⟩)
      · exact mem_union_right _ h
    have hsubA : (Q.filter fun q => G.Adj c q) ⊆ G.neighborFinset c := by
      intro q hq
      rw [SimpleGraph.mem_neighborFinset]
      exact (mem_filter.mp hq).2
    have h1 := card_le_card hsub
    have h2 := card_union_le (G.neighborFinset c \ (Q.filter fun q => G.Adj c q)) Y
    have h3 := card_sdiff_add_card_eq_card hsubA
    have h5 := g.degree_le c
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h5
    show (anchors G' (univ \ Q) c).card ≤ 9
    omega
  have hdeg' : ∀ v ∈ univ \ Q, degIn G' (univ \ Q) v ≤ 9 := by
    intro v hv
    by_cases hvx : v = x
    · rw [hvx]
      refine hcentre x Y₁ dx (fun u hu => ?_)
      rcases hnew x u hu with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, h'⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd rfl (hY₁ x h).2.1
      · exact absurd h.symm (hY₂ u h').2.2.2.2
      · exact absurd rfl (hY₂ x h).2.1
    · by_cases hvp : v = p
      · rw [hvp]
        refine hcentre p Y₂ dp (fun u hu => ?_)
        rcases hnew p u hu with h | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact absurd (hvp.trans h) hvx
        · exact absurd rfl (hY₁ p h).2.2
        · exact Or.inr h
        · exact absurd rfl (hY₂ p h).2.2.1
      · have hgen : ∀ u, G'.Adj v u → G.Adj v u ∨ (u = x ∧ v ∈ Y₁) ∨ (u = p ∧ v ∈ Y₂) := by
          intro u hu
          rcases hnew v u hu with h | ⟨h, -⟩ | h | ⟨h, -⟩ | h
          · exact Or.inl h
          · exact absurd h hvx
          · exact Or.inr (Or.inl h)
          · exact absurd h hvp
          · exact Or.inr (Or.inr h)
        by_cases h1 : v ∈ Y₁
        · by_cases h2 : v ∈ Y₂
          · exact degIn_gain_two g.degree_le G' (z₁ := x) (z₂ := p) (hYq₁ v h1) (hYq₂ v h2) hq12
              (hQR q₁ hq₁) (hQR q₂ hq₂) (fun u hu => by
                rcases hgen u hu with h | ⟨h, -⟩ | ⟨h, -⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr h))
          · exact degIn_gain_one g.degree_le G' (z := x) (hYq₁ v h1) (hQR q₁ hq₁) (fun u hu => by
              rcases hgen u hu with h | ⟨h, -⟩ | ⟨-, h⟩
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h h2)
        · by_cases h2 : v ∈ Y₂
          · exact degIn_gain_one g.degree_le G' (z := p) (hYq₂ v h2) (hQR q₂ hq₂) (fun u hu => by
              rcases hgen u hu with h | ⟨-, h⟩ | ⟨h, -⟩
              · exact Or.inl h
              · exact absurd h h1
              · exact Or.inr h)
          · exact degIn_gain_none g.degree_le G' (fun u hu => by
              rcases hgen u hu with h | ⟨-, h⟩ | ⟨-, h⟩
              · exact h
              · exact absurd h h1
              · exact absurd h h2)
  have hK' : ∀ K ⊆ univ \ Q, ¬ G'.IsNClique 9 K := by
    intro K _ hK
    have hK2 : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v ∨ (u = x ∧ v ∈ Y₁) ∨ (v = x ∧ u ∈ Y₁) ∨
        (u = p ∧ v ∈ Y₂) ∨ (v = p ∧ u ∈ Y₂) := fun u hu v hv huv =>
      hnew u v (hK.1 (mem_coe.mpr hu) (mem_coe.mpr hv) huv)
    by_cases hxK : x ∈ K
    · by_cases hpK : p ∈ K ∧ p ≠ x
      · obtain ⟨hpK, hpx⟩ := hpK
        have hxpadj : G.Adj x p := by
          rcases hK2 x hxK p hpK (fun e => hpx e.symm) with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd rfl (hY₁ p h).2.2
          · exact absurd h hpx
          · exact absurd h.symm hpx
          · exact absurd rfl (hY₂ x h).2.1
        obtain ⟨Z, hZm, hZc⟩ : ∃ Z : Finset V,
            (∀ z, z ∈ Z ↔ z ∈ K ∧ z ≠ x ∧ z ≠ p) ∧ Z.card = 7 := by
          refine ⟨(K.erase x).erase p, fun z => ?_, ?_⟩
          · simp only [mem_erase]
            tauto
          · have e1 := card_erase_of_mem hxK
            have e2 := card_erase_of_mem (mem_erase.mpr ⟨hpx, hpK⟩ : p ∈ K.erase x)
            have e3 := hK.2
            omega
        have hZ : G.IsNClique 7 Z := by
          refine ⟨fun u hu v hv huv => ?_, hZc⟩
          obtain ⟨huK, hux, hup⟩ := (hZm u).mp (mem_coe.mp hu)
          obtain ⟨hvK, hvx, hvp⟩ := (hZm v).mp (mem_coe.mp hv)
          rcases hK2 u huK v hvK huv with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · exact absurd h hux
          · exact absurd h hvx
          · exact absurd h hup
          · exact absurd h hvp
        have hxZ : x ∉ Z := fun h => ((hZm x).mp h).2.1 rfl
        have hpZ : p ∉ Z := fun h => ((hZm p).mp h).2.2 rfl
        have hYx : ∀ z ∈ Z, ¬ G.Adj x z → z ∈ Y₁ := by
          intro z hz hn
          obtain ⟨hzK, hzx, hzp⟩ := (hZm z).mp hz
          rcases hK2 x hxK z hzK (fun e => hzx e.symm) with h | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact absurd h hn
          · exact h
          · exact absurd h hzx
          · exact absurd h.symm hpx
          · exact absurd h hzp
        have hYp : ∀ z ∈ Z, ¬ G.Adj p z → z ∈ Y₂ := by
          intro z hz hn
          obtain ⟨hzK, hzx, hzp⟩ := (hZm z).mp hz
          rcases hK2 p hpK z hzK (fun e => hzp e.symm) with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd h hn
          · exact absurd h hpx
          · exact absurd h hzx
          · exact h
          · exact absurd h hzp
        have hsx : (Z.filter fun z => ¬ G.Adj x z) ⊆ Y₁ := fun z hz =>
          hYx z (mem_filter.mp hz).1 (mem_filter.mp hz).2
        have hsp : (Z.filter fun z => ¬ G.Adj p z) ⊆ Y₂ := fun z hz =>
          hYp z (mem_filter.mp hz).1 (mem_filter.mp hz).2
        have cx := (card_le_card hsx).trans c₁
        have cp := (card_le_card hsp).trans c₂
        by_cases hex : ∃ y ∈ Z, ∃ y' ∈ Z, y ≠ y' ∧ ¬ G.Adj x y ∧ ¬ G.Adj p y'
        · obtain ⟨y, hy, y', hy', hyy, nxy, npy⟩ := hex
          exact nine_split g hZ hxZ hpZ hxpadj hy hy' hyy nxy npy cx cp
        · push Not at hex
          by_cases hxall : ∀ z ∈ Z, G.Adj x z
          · refine nine_star_set g hK.2 c₂ hpK (fun u hu v hv huv => ?_)
            rcases hK2 u hu v hv huv with h | ⟨h, h'⟩ | ⟨h, h'⟩ | h | h
            · exact Or.inl h
            · refine Or.inl ?_
              rw [h]
              exact hxall v ((hZm v).mpr ⟨hv, (hY₁ v h').2.1, (hY₁ v h').2.2⟩)
            · refine Or.inl ?_
              rw [h]
              exact (hxall u ((hZm u).mpr ⟨hu, (hY₁ u h').2.1, (hY₁ u h').2.2⟩)).symm
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · push Not at hxall
            obtain ⟨y₀, hy₀, nxy₀⟩ := hxall
            by_cases hpall : ∀ z ∈ Z, G.Adj p z
            · refine nine_star_set g hK.2 c₁ hxK (fun u hu v hv huv => ?_)
              rcases hK2 u hu v hv huv with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
              · refine Or.inl ?_
                rw [h]
                exact hpall v ((hZm v).mpr ⟨hv, (hY₂ v h').2.1, (hY₂ v h').2.2.1⟩)
              · refine Or.inl ?_
                rw [h]
                exact (hpall u ((hZm u).mpr ⟨hu, (hY₂ u h').2.1, (hY₂ u h').2.2.1⟩)).symm
            · push Not at hpall
              obtain ⟨y₁, hy₁, npy₁⟩ := hpall
              have e01 : y₀ = y₁ := by
                by_contra hne
                exact npy₁ (hex y₀ hy₀ y₁ hy₁ hne nxy₀)
              have hxonly : ∀ z ∈ Z, z ≠ y₀ → G.Adj x z := by
                intro z hz hzy
                by_contra hn
                exact npy₁ (hex z hz y₁ hy₁ (by rw [← e01]; exact hzy) hn)
              have hponly : ∀ z ∈ Z, z ≠ y₀ → G.Adj p z := fun z hz hzy =>
                hex y₀ hy₀ z hz (fun e => hzy e.symm) nxy₀
              have hy₀K := ((hZm y₀).mp hy₀).1
              have hxp2 : ({x, p} : Finset V).card ≤ 2 := (card_pair (fun e => hpx e.symm)).le
              refine nine_star_set g hK.2 hxp2 hy₀K (fun u hu v hv huv => ?_)
              rcases hK2 u hu v hv huv with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
              · exact Or.inl h
              · have hvZ := (hZm v).mpr ⟨hv, (hY₁ v h').2.1, (hY₁ v h').2.2⟩
                by_cases e : v = y₀
                · exact Or.inr (Or.inr ⟨e, by rw [h]; exact mem_insert_self _ _⟩)
                · exact Or.inl (by rw [h]; exact hxonly v hvZ e)
              · have huZ := (hZm u).mpr ⟨hu, (hY₁ u h').2.1, (hY₁ u h').2.2⟩
                by_cases e : u = y₀
                · exact Or.inr (Or.inl ⟨e, by rw [h]; exact mem_insert_self _ _⟩)
                · exact Or.inl (by rw [h]; exact (hxonly u huZ e).symm)
              · have hvZ := (hZm v).mpr ⟨hv, (hY₂ v h').2.1, (hY₂ v h').2.2.1⟩
                by_cases e : v = y₀
                · exact Or.inr (Or.inr ⟨e, by
                    rw [h]
                    exact mem_insert_of_mem (mem_singleton_self _)⟩)
                · exact Or.inl (by rw [h]; exact hponly v hvZ e)
              · have huZ := (hZm u).mpr ⟨hu, (hY₂ u h').2.1, (hY₂ u h').2.2.1⟩
                by_cases e : u = y₀
                · exact Or.inr (Or.inl ⟨e, by
                    rw [h]
                    exact mem_insert_of_mem (mem_singleton_self _)⟩)
                · exact Or.inl (by rw [h]; exact (hponly u huZ e).symm)
      · refine nine_star_set g hK.2 c₁ hxK (fun u hu v hv huv => ?_)
        rcases hK2 u hu v hv huv with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact (hpK ⟨by rw [← h]; exact hu, (hY₂ v h').2.2.2.2⟩).elim
        · exact (hpK ⟨by rw [← h]; exact hv, (hY₂ u h').2.2.2.2⟩).elim
    · by_cases hpK : p ∈ K
      · refine nine_star_set g hK.2 c₂ hpK (fun u hu v hv huv => ?_)
        rcases hK2 u hu v hv huv with h | ⟨h, -⟩ | ⟨h, -⟩ | h | h
        · exact Or.inl h
        · exact (hxK (by rw [← h]; exact hu)).elim
        · exact (hxK (by rw [← h]; exact hv)).elim
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · apply g.cliqueFree K
        refine ⟨fun u hu v hv huv => ?_, hK.2⟩
        rcases hK2 u (mem_coe.mp hu) v (mem_coe.mp hv) huv with
          h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · exact (hxK (by rw [← h]; exact mem_coe.mp hu)).elim
        · exact (hxK (by rw [← h]; exact mem_coe.mp hv)).elim
        · exact (hpK (by rw [← h]; exact mem_coe.mp hu)).elim
        · exact (hpK (by rw [← h]; exact mem_coe.mp hv)).elim
  obtain ⟨φ, hφ⟩ := fin_of_colOn (g.childMinimal.colOn_of_le G' hle hRne hdeg' hK')
  refine ⟨φ, fun u v hu hv huv => hφ u ((hRmem u).mpr hu) v ((hRmem v).mpr hv) (hle u v huv),
    fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨hyQ, hyx, -⟩ := hY₁ y hy
    exact hφ x ((hRmem x).mpr hx) y ((hRmem y).mpr hyQ)
      ((hadj x y).mpr (Or.inr ⟨fun e => hyx e.symm, Or.inl (Or.inl ⟨rfl, hy⟩)⟩))
  · obtain ⟨hyQ, -, hyp, hpQ, -⟩ := hY₂ y hy
    exact hφ p ((hRmem p).mpr hpQ) y ((hRmem y).mpr hyQ)
      ((hadj p y).mpr (Or.inr ⟨fun e => hyp e.symm, Or.inl (Or.inr ⟨rfl, hy⟩)⟩))

/-- First case: a neighbour `a` of `x` in `Q` has no other neighbour outside `Q`. -/
theorem ext_one_free (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x a b : V}
    (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (honly : ∀ u, u ∉ Q → G.Adj a u → u = x) : False := by
  obtain ⟨q, hq, hxq⟩ : ∃ q ∈ Q, ¬ G.Adj x q := by
    by_contra hno
    push Not at hno
    exact g.cliqueFree _ (hQ.insert (fun q hq => hno q hq))
  have hqa : q ≠ a := fun e => hxq (by rw [e]; exact hxa)
  have h2 : 1 < (Q.filter fun q => G.Adj x q).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab⟩
  have hY1c := out_card_le g.degree_le hQ hq
  obtain ⟨φ, hφ, hφ1, -⟩ := two_stars g hQ (x := x) (p := x) (q₁ := q) (q₂ := a)
    (Y₁ := univ.filter fun y => y ∉ Q ∧ G.Adj q y) (Y₂ := (∅ : Finset V)) hx
    (fun y hy => by
      obtain ⟨-, hyQ, hqy⟩ := mem_filter.mp hy
      have hyx : y ≠ x := fun e => hxq (by rw [← e]; exact hqy.symm)
      exact ⟨hyQ, hyx, hyx⟩)
    (fun y hy => absurd hy (notMem_empty y))
    hY1c (by rw [card_empty]; omega) (by omega) (by rw [card_empty]; omega)
    hq ha hqa (fun y hy => (mem_filter.mp hy).2.2.symm) (fun y hy => absurd hy (notMem_empty y))
  have hxq' : φ x ∉ Attach.seen G Q φ q := by
    intro h
    obtain ⟨y, hyQ, hqy, hy⟩ := Attach.mem_seen.mp h
    exact hφ1 y (mem_filter.mpr ⟨mem_univ _, hyQ, hqy⟩) hy.symm
  have hsa : ∀ c, c ∈ Attach.seen G Q φ a → c = φ x := by
    intro c hc
    obtain ⟨u, huQ, hau, hu⟩ := Attach.mem_seen.mp hc
    rw [← hu, honly u huQ hau]
  have hxb' : φ x ∈ Attach.seen G Q φ b := Attach.mem_seen.mpr ⟨x, hx, hxb.symm, rfl⟩
  rcases Attach.k8_alternative Q hQ.2 (fun q' hq' => out_card_le g.degree_le hQ hq') φ hφ
    g.not_colorable with ⟨c, hc⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
  · have e := hsa c (hc a ha)
    have h := hc q hq
    rw [e] at h
    exact hxq' h
  · by_cases haS : a ∈ S
    · have hsub : C ⊆ {φ x} := by
        intro c hcC
        rw [mem_singleton]
        exact hsa c (by rw [hSC a haS]; exact hcC)
      have h3 := card_le_card hsub
      rw [card_singleton] at h3
      omega
    · have hbS := mem_of_seven hQ.2 hS hS7 ha haS hb hab.symm
      have hqS := mem_of_seven hQ.2 hS hS7 ha haS hq hqa
      have h3 := hxb'
      rw [hSC b hbS, ← hSC q hqS] at h3
      exact hxq' h3

/-- Second case: the neighbours `a`, `b` of `x` in `Q` have further outside neighbours `a'`, `b'`,
and these are different. -/
theorem ext_two_sep (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x a b a' b' : V}
    (hx : x ∉ Q) (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (ha'Q : a' ∉ Q) (ha'x : a' ≠ x) (haa' : G.Adj a a')
    (hb'Q : b' ∉ Q) (hb'x : b' ≠ x) (hbb' : G.Adj b b') (hne : a' ≠ b') : False := by
  have h3x := le_three_of_eight g hQ hx
  have h3a := le_three_of_eight g hQ ha'Q
  obtain ⟨q, hq, hxq, ha'q⟩ : ∃ q ∈ Q, ¬ G.Adj x q ∧ ¬ G.Adj a' q := by
    by_contra hno
    push Not at hno
    have hsub : Q ⊆ (Q.filter fun q => G.Adj x q) ∪ (Q.filter fun q => G.Adj a' q) := by
      intro q hq
      by_cases h : G.Adj x q
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, hno q hq h⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le (Q.filter fun q => G.Adj x q) (Q.filter fun q => G.Adj a' q)
    have h4 := hQ.2
    omega
  have hqa : q ≠ a := fun e => hxq (by rw [e]; exact hxa)
  have hqb : q ≠ b := fun e => hxq (by rw [e]; exact hxb)
  have h2 : 1 < (Q.filter fun q => G.Adj x q).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab⟩
  have h1a : 0 < (Q.filter fun q => G.Adj a' q).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, haa'.symm⟩⟩
  have hY1c := out_card_le g.degree_le hQ hq
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := two_stars g hQ (x := x) (p := a') (q₁ := q) (q₂ := b)
    (Y₁ := univ.filter fun y => y ∉ Q ∧ G.Adj q y) (Y₂ := ({b'} : Finset V)) hx
    (fun y hy => by
      obtain ⟨-, hyQ, hqy⟩ := mem_filter.mp hy
      exact ⟨hyQ, fun e => hxq (by rw [← e]; exact hqy.symm),
        fun e => ha'q (by rw [← e]; exact hqy.symm)⟩)
    (fun y hy => by
      rw [mem_singleton] at hy
      rw [hy]
      exact ⟨hb'Q, hb'x, hne.symm, ha'Q, ha'x⟩)
    hY1c (by rw [card_singleton]; omega) (by omega) (by rw [card_singleton]; omega)
    hq hb hqb (fun y hy => (mem_filter.mp hy).2.2.symm)
    (fun y hy => by
      rw [mem_singleton] at hy
      rw [hy]
      exact hbb'.symm)
  have hxq' : φ x ∉ Attach.seen G Q φ q := by
    intro h
    obtain ⟨y, hyQ, hqy, hy⟩ := Attach.mem_seen.mp h
    exact hφ1 y (mem_filter.mpr ⟨mem_univ _, hyQ, hqy⟩) hy.symm
  have hne' : φ a' ≠ φ b' := hφ2 b' (mem_singleton_self _)
  have oa : ∀ u, u ∉ Q → G.Adj a u → u = x ∨ u = a' := fun u hu hau =>
    out_only g.degree_le hQ ha hx ha'Q (fun e => ha'x e.symm) hxa.symm haa' hu hau
  have ob : ∀ u, u ∉ Q → G.Adj b u → u = x ∨ u = b' := fun u hu hbu =>
    out_only g.degree_le hQ hb hx hb'Q (fun e => hb'x e.symm) hxb.symm hbb' hu hbu
  have hxa' : φ x ∈ Attach.seen G Q φ a := Attach.mem_seen.mpr ⟨x, hx, hxa.symm, rfl⟩
  have hxb' : φ x ∈ Attach.seen G Q φ b := Attach.mem_seen.mpr ⟨x, hx, hxb.symm, rfl⟩
  have hboth : ∀ c, c ∈ Attach.seen G Q φ a → c ∈ Attach.seen G Q φ b → c = φ x := by
    intro c h1 h2
    obtain ⟨u, huQ, hau, hu⟩ := Attach.mem_seen.mp h1
    obtain ⟨v, hvQ, hbv, hv⟩ := Attach.mem_seen.mp h2
    rcases oa u huQ hau with e | e
    · rw [← hu, e]
    · rcases ob v hvQ hbv with e' | e'
      · rw [← hv, e']
      · exfalso
        rw [e] at hu
        rw [e'] at hv
        exact hne' (hu.trans hv.symm)
  rcases Attach.k8_alternative Q hQ.2 (fun q' hq' => out_card_le g.degree_le hQ hq') φ hφ
    g.not_colorable with ⟨c, hc⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
  · have e := hboth c (hc a ha) (hc b hb)
    have h := hc q hq
    rw [e] at h
    exact hxq' h
  · by_cases haS : a ∈ S
    · by_cases hbS : b ∈ S
      · have hsub : C ⊆ {φ x} := by
          intro c hcC
          rw [mem_singleton]
          refine hboth c ?_ ?_
          · rw [hSC a haS]
            exact hcC
          · rw [hSC b hbS]
            exact hcC
        have h3 := card_le_card hsub
        rw [card_singleton] at h3
        omega
      · have hqS := mem_of_seven hQ.2 hS hS7 hb hbS hq hqb
        have h3 := hxa'
        rw [hSC a haS, ← hSC q hqS] at h3
        exact hxq' h3
    · have hbS := mem_of_seven hQ.2 hS hS7 ha haS hb hab.symm
      have hqS := mem_of_seven hQ.2 hS hS7 ha haS hq hqa
      have h3 := hxb'
      rw [hSC b hbS, ← hSC q hqS] at h3
      exact hxq' h3

/-- Third case: a second vertex `w` outside `Q` is adjacent to both `a` and `b`. -/
theorem ext_twins (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x w a b : V}
    (hx : x ∉ Q) (hw : w ∉ Q) (hwx : w ≠ x) (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hwa : G.Adj w a) (hwb : G.Adj w b) : False := by
  have h3x := le_three_of_eight g hQ hx
  have h3w := le_three_of_eight g hQ hw
  obtain ⟨q₁, hq₁f, q₂, hq₂f, hq12⟩ :
      ∃ q₁ ∈ Q.filter (fun q => ¬ G.Adj x q ∧ ¬ G.Adj w q),
        ∃ q₂ ∈ Q.filter (fun q => ¬ G.Adj x q ∧ ¬ G.Adj w q), q₁ ≠ q₂ := by
    apply one_lt_card.mp
    have hsub : Q ⊆ (Q.filter fun q => G.Adj x q) ∪ (Q.filter fun q => G.Adj w q) ∪
        (Q.filter fun q => ¬ G.Adj x q ∧ ¬ G.Adj w q) := by
      intro q hq
      by_cases h1 : G.Adj x q
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq, h1⟩))
      · by_cases h2 : G.Adj w q
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq, h2⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hq, h1, h2⟩)
    have c1 := card_le_card hsub
    have c2 := card_union_le ((Q.filter fun q => G.Adj x q) ∪ (Q.filter fun q => G.Adj w q))
      (Q.filter fun q => ¬ G.Adj x q ∧ ¬ G.Adj w q)
    have c3 := card_union_le (Q.filter fun q => G.Adj x q) (Q.filter fun q => G.Adj w q)
    have c4 := hQ.2
    omega
  obtain ⟨hq₁, hxq₁, hwq₁⟩ := mem_filter.mp hq₁f
  obtain ⟨hq₂, hxq₂, hwq₂⟩ := mem_filter.mp hq₂f
  have h2x : 1 < (Q.filter fun q => G.Adj x q).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab⟩
  have h2w : 1 < (Q.filter fun q => G.Adj w q).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hwa⟩, b, mem_filter.mpr ⟨hb, hwb⟩, hab⟩
  have hY1c := out_card_le g.degree_le hQ hq₁
  have hY2c := out_card_le g.degree_le hQ hq₂
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := two_stars g hQ (x := x) (p := w) (q₁ := q₁) (q₂ := q₂)
    (Y₁ := univ.filter fun y => y ∉ Q ∧ G.Adj q₁ y)
    (Y₂ := univ.filter fun y => y ∉ Q ∧ G.Adj q₂ y) hx
    (fun y hy => by
      obtain ⟨-, hyQ, hqy⟩ := mem_filter.mp hy
      exact ⟨hyQ, fun e => hxq₁ (by rw [← e]; exact hqy.symm),
        fun e => hwq₁ (by rw [← e]; exact hqy.symm)⟩)
    (fun y hy => by
      obtain ⟨-, hyQ, hqy⟩ := mem_filter.mp hy
      exact ⟨hyQ, fun e => hxq₂ (by rw [← e]; exact hqy.symm),
        fun e => hwq₂ (by rw [← e]; exact hqy.symm), hw, hwx⟩)
    hY1c hY2c (by omega) (by omega) hq₁ hq₂ hq12
    (fun y hy => (mem_filter.mp hy).2.2.symm) (fun y hy => (mem_filter.mp hy).2.2.symm)
  have hx1 : φ x ∉ Attach.seen G Q φ q₁ := by
    intro h
    obtain ⟨y, hyQ, hqy, hy⟩ := Attach.mem_seen.mp h
    exact hφ1 y (mem_filter.mpr ⟨mem_univ _, hyQ, hqy⟩) hy.symm
  have hw2 : φ w ∉ Attach.seen G Q φ q₂ := by
    intro h
    obtain ⟨y, hyQ, hqy, hy⟩ := Attach.mem_seen.mp h
    exact hφ2 y (mem_filter.mpr ⟨mem_univ _, hyQ, hqy⟩) hy.symm
  have hxs : ∀ t, G.Adj x t → φ x ∈ Attach.seen G Q φ t := fun t hxt =>
    Attach.mem_seen.mpr ⟨x, hx, hxt.symm, rfl⟩
  have hws : ∀ t, G.Adj w t → φ w ∈ Attach.seen G Q φ t := fun t hwt =>
    Attach.mem_seen.mpr ⟨w, hw, hwt.symm, rfl⟩
  rcases Attach.k8_alternative Q hQ.2 (fun q' hq' => out_card_le g.degree_le hQ hq') φ hφ
    g.not_colorable with ⟨c, hc⟩ | ⟨S, hS, hS7, C, hC, hSC⟩
  · obtain ⟨u, huQ, hau, hu⟩ := Attach.mem_seen.mp (hc a ha)
    rcases out_only g.degree_le hQ ha hx hw (fun e => hwx e.symm) hxa.symm hwa.symm huQ hau
      with e | e
    · have h := hc q₁ hq₁
      rw [← hu, e] at h
      exact hx1 h
    · have h := hc q₂ hq₂
      rw [← hu, e] at h
      exact hw2 h
  · have fin : ∀ t, t ∈ S → G.Adj x t → G.Adj w t → False := by
      intro t ht hxt hwt
      by_cases h1 : q₁ ∈ S
      · have h3 := hxs t hxt
        rw [hSC t ht, ← hSC q₁ h1] at h3
        exact hx1 h3
      · have h2 := mem_of_seven hQ.2 hS hS7 hq₁ h1 hq₂ hq12.symm
        have h3 := hws t hwt
        rw [hSC t ht, ← hSC q₂ h2] at h3
        exact hw2 h3
    by_cases haS : a ∈ S
    · exact fin a haS hxa hwa
    · exact fin b (mem_of_seven hQ.2 hS hS7 ha haS hb hab.symm) hxb hwb

/-- **A vertex outside an 8-clique sees at most one of its vertices** (minimum-order
counterexample).  Corollary 2.11 of Cranston and Rabern at `k = 9`. -/
theorem le_one_of_eight (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {x : V}
    (hx : x ∉ Q) : (Q.filter fun q => G.Adj x q).card ≤ 1 := by
  by_contra hcon
  obtain ⟨a, haf, b, hbf, hab⟩ :=
    one_lt_card.mp (by omega : 1 < (Q.filter fun q => G.Adj x q).card)
  have ha := (mem_filter.mp haf).1
  have hxa := (mem_filter.mp haf).2
  have hb := (mem_filter.mp hbf).1
  have hxb := (mem_filter.mp hbf).2
  by_cases htw : ∃ w, w ∉ Q ∧ w ≠ x ∧ G.Adj w a ∧ G.Adj w b
  · obtain ⟨w, hw, hwx, hwa, hwb⟩ := htw
    exact ext_twins g hQ hx hw hwx ha hb hab hxa hxb hwa hwb
  push Not at htw
  by_cases ha' : ∃ a', a' ∉ Q ∧ a' ≠ x ∧ G.Adj a a'
  · by_cases hb' : ∃ b', b' ∉ Q ∧ b' ≠ x ∧ G.Adj b b'
    · obtain ⟨a', ha'Q, ha'x, haa'⟩ := ha'
      obtain ⟨b', hb'Q, hb'x, hbb'⟩ := hb'
      have hne : a' ≠ b' := fun e =>
        htw a' ha'Q ha'x haa'.symm (by rw [e]; exact hbb'.symm)
      exact ext_two_sep g hQ hx ha hb hab hxa hxb ha'Q ha'x haa' hb'Q hb'x hbb' hne
    · push Not at hb'
      exact ext_one_free g hQ hx hb ha hab.symm hxb hxa (fun u hu hbu => by
        by_contra hux
        exact hb' u hu hux hbu)
  · push Not at ha'
    exact ext_one_free g hQ hx ha hb hab hxa hxb (fun u hu hau => by
      by_contra hux
      exact ha' u hu hux hau)

/-- **Two different 8-cliques are disjoint.** -/
theorem eight_cliques_disjoint (g : Minimum G) {Q Q' : Finset V} (hQ : G.IsNClique 8 Q)
    (hQ' : G.IsNClique 8 Q') (hne : Q ≠ Q') : Disjoint Q Q' := by
  obtain ⟨x, hxQ', hxQ⟩ : ∃ x ∈ Q', x ∉ Q := by
    by_contra h
    push Not at h
    have c1 := hQ.2
    have c2 := hQ'.2
    exact hne (eq_of_subset_of_card_le h (by omega)).symm
  have hsub : Q ∩ Q' ⊆ Q.filter fun q => G.Adj x q := by
    intro y hy
    have hy' := mem_inter.mp hy
    exact mem_filter.mpr ⟨hy'.1, hQ'.1 (mem_coe.mpr hxQ') (mem_coe.mpr hy'.2)
      (fun e => hxQ (by rw [e]; exact hy'.1))⟩
  have h1 := (card_le_card hsub).trans (le_one_of_eight g hQ hxQ)
  rw [disjoint_left]
  intro v hv hv'
  have hdisj : Disjoint (Q.erase v) (Q'.erase v) := by
    rw [disjoint_left]
    intro t ht ht'
    have h2 : 1 < (Q ∩ Q').card := one_lt_card.mpr ⟨v, mem_inter.mpr ⟨hv, hv'⟩, t,
      mem_inter.mpr ⟨(mem_erase.mp ht).2, (mem_erase.mp ht').2⟩,
      fun e => (mem_erase.mp ht).1 e.symm⟩
    omega
  have hsubN : Q.erase v ∪ Q'.erase v ⊆ G.neighborFinset v := by
    intro t ht
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.mp ht with h | h
    · exact hQ.1 (mem_coe.mpr hv) (mem_coe.mpr (mem_erase.mp h).2)
        (fun e => (mem_erase.mp h).1 e.symm)
    · exact hQ'.1 (mem_coe.mpr hv') (mem_coe.mpr (mem_erase.mp h).2)
        (fun e => (mem_erase.mp h).1 e.symm)
  have c1 := card_le_card hsubN
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hv, card_erase_of_mem hv', hQ.2, hQ'.2,
    SimpleGraph.card_neighborFinset_eq_degree] at c1
  have c2 := g.degree_le v
  omega

/-- **At most one vertex of an 8-clique has a single neighbour outside it.** -/
theorem low_unique (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q₁ q₂ x₁ x₂ : V}
    (h₁ : q₁ ∈ Q) (h₂ : q₂ ∈ Q)
    (o₁ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₁ x) = {x₁})
    (o₂ : (univ.filter fun x => x ∉ Q ∧ G.Adj q₂ x) = {x₂}) : q₁ = q₂ := by
  by_contra hne
  have e := two_low_same g hQ h₁ h₂ o₁ o₂
  have m1 : x₁ ∈ univ.filter fun x => x ∉ Q ∧ G.Adj q₁ x := by
    rw [o₁]
    exact mem_singleton_self _
  have m2 : x₂ ∈ univ.filter fun x => x ∉ Q ∧ G.Adj q₂ x := by
    rw [o₂]
    exact mem_singleton_self _
  obtain ⟨-, hx₁, a₁⟩ := mem_filter.mp m1
  obtain ⟨-, -, a₂⟩ := mem_filter.mp m2
  rw [← e] at a₂
  have h := le_one_of_eight g hQ hx₁
  have h2 : 1 < (Q.filter fun q => G.Adj x₁ q).card := one_lt_card.mpr
    ⟨q₁, mem_filter.mpr ⟨h₁, a₁.symm⟩, q₂, mem_filter.mpr ⟨h₂, a₂.symm⟩, hne⟩
  omega

/-! ### A normal form: the vertices of degree 8 form a clique

Adding an edge between two non-adjacent vertices of degree at most 8 keeps the degrees at most nine,
creates no 9-clique (`nine_two`), keeps the graph non-8-colourable and does not change the number of
vertices.  So a minimum-order counterexample can be chosen with its vertices of degree 8 pairwise
adjacent. -/

/-- **An edge can be added between two non-adjacent vertices of degree at most 8**: the result is
again a minimum-order counterexample. -/
theorem add_low_edge (g : Minimum G) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (du : G.degree u ≤ 8) (dv : G.degree v ≤ 8) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), Minimum G' ∧
      ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  obtain ⟨G', hadj0⟩ : ∃ G' : SimpleGraph V, ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a ≠ b ∧
      ((a = u ∧ b = v) ∨ (b = u ∧ a = v))) :=
    ⟨G ⊔ SimpleGraph.fromRel (fun a b => a = u ∧ b = v),
      fun a b => by simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]⟩
  have hadj : ∀ a b, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    rw [hadj0]
    constructor
    · rintro (h | ⟨-, h | ⟨h1, h2⟩⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨fun e => huv (h1.symm.trans (e.trans h2)), Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨fun e => huv (h2.symm.trans (e.symm.trans h1)), Or.inr ⟨h2, h1⟩⟩
  haveI inst : DecidableRel G'.Adj := Classical.decRel _
  refine ⟨G', inst, ?_, hadj⟩
  have hle : G ≤ G' := fun a b h => (hadj a b).mpr (Or.inl h)
  have hdeg : ∀ w, G'.degree w ≤ 9 := by
    intro w
    by_cases hwu : w = u
    · have hsub : G'.neighborFinset w ⊆ insert v (G.neighborFinset w) := by
        intro t ht
        rw [SimpleGraph.mem_neighborFinset] at ht
        rcases (hadj w t).mp ht with h | ⟨-, h⟩ | ⟨h, -⟩
        · exact mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact h)
        · rw [h]
          exact mem_insert_self _ _
        · exact absurd (hwu.symm.trans h) huv
      have h1 := card_le_card hsub
      have h2 := card_insert_le v (G.neighborFinset w)
      have h3 : (G.neighborFinset w).card ≤ 8 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hwu]
        exact du
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    · by_cases hwv : w = v
      · have hsub : G'.neighborFinset w ⊆ insert u (G.neighborFinset w) := by
          intro t ht
          rw [SimpleGraph.mem_neighborFinset] at ht
          rcases (hadj w t).mp ht with h | ⟨h, -⟩ | ⟨-, h⟩
          · exact mem_insert_of_mem (by rw [SimpleGraph.mem_neighborFinset]; exact h)
          · exact absurd h hwu
          · rw [h]
            exact mem_insert_self _ _
        have h1 := card_le_card hsub
        have h2 := card_insert_le u (G.neighborFinset w)
        have h3 : (G.neighborFinset w).card ≤ 8 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hwv]
          exact dv
        rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      · have hsub : G'.neighborFinset w ⊆ G.neighborFinset w := by
          intro t ht
          rw [SimpleGraph.mem_neighborFinset] at ht
          rcases (hadj w t).mp ht with h | ⟨h, -⟩ | ⟨h, -⟩
          · rw [SimpleGraph.mem_neighborFinset]
            exact h
          · exact absurd h hwu
          · exact absurd h hwv
        have h1 := card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          SimpleGraph.card_neighborFinset_eq_degree] at h1
        exact h1.trans (g.degree_le w)
  have hfree : G'.CliqueFree 9 := by
    intro K hK
    by_cases hin : u ∈ K ∧ v ∈ K
    · exact nine_two g hK.2 hin.1 hin.2 hin.1 hin.2 (fun a ha b hb hab => by
        rcases (hadj a b).mp (hK.1 (mem_coe.mpr ha) (mem_coe.mpr hb) hab) with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    · apply g.cliqueFree K
      refine ⟨fun a ha b hb hab => ?_, hK.2⟩
      rcases (hadj a b).mp (hK.1 ha hb hab) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h
      · exact (hin ⟨by rw [← h1]; exact mem_coe.mp ha, by rw [← h2]; exact mem_coe.mp hb⟩).elim
      · exact (hin ⟨by rw [← h2]; exact mem_coe.mp hb, by rw [← h1]; exact mem_coe.mp ha⟩).elim
  exact { degree_le := hdeg, cliqueFree := hfree,
          not_colorable := fun h => g.not_colorable (h.mono_left hle), fewest := g.fewest }

/-- **Normal form.**  Above any minimum-order counterexample on the same vertices there is one whose
vertices of degree at most 8 are pairwise adjacent. -/
theorem exists_low_clique (g : Minimum G) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), Minimum G' ∧ G ≤ G' ∧
      ∀ u v, u ≠ v → G'.degree u ≤ 8 → G'.degree v ≤ 8 → G'.Adj u v := by
  have key : ∀ n : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], Minimum H →
      {p : V × V | ¬ H.Adj p.1 p.2}.ncard = n →
      ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), Minimum G' ∧ H ≤ G' ∧
        ∀ u v, u ≠ v → G'.degree u ≤ 8 → G'.degree v ≤ 8 → G'.Adj u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro H instH hH hn
      by_cases hall : ∀ u v, u ≠ v → H.degree u ≤ 8 → H.degree v ≤ 8 → H.Adj u v
      · exact ⟨H, instH, hH, le_rfl, hall⟩
      · push Not at hall
        obtain ⟨u, v, huv, du, dv, hnadj⟩ := hall
        obtain ⟨G₁, inst₁, hG₁, hadj₁⟩ := add_low_edge hH huv hnadj du dv
        have hle : H ≤ G₁ := fun a b h => (hadj₁ a b).mpr (Or.inl h)
        have hss : {p : V × V | ¬ G₁.Adj p.1 p.2} ⊂ {p : V × V | ¬ H.Adj p.1 p.2} := by
          refine ⟨fun p hp h => hp (hle h), fun hsub => ?_⟩
          have h1 : (u, v) ∈ {p : V × V | ¬ H.Adj p.1 p.2} := hnadj
          exact hsub h1 ((hadj₁ u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        have hlt := Set.ncard_lt_ncard hss
        rw [hn] at hlt
        obtain ⟨G', inst', hmin, hle', hlow⟩ := ih _ hlt G₁ hG₁ rfl
        exact ⟨G', inst', hmin, hle.trans hle', hlow⟩
  exact key _ G g rfl

/-- Every vertex of a minimum-order counterexample has degree at least 8. -/
theorem eight_le_degree (g : Minimum G) (v : V) : 8 ≤ G.degree v :=
  (g.crit.le_degIn (mem_univ v)).trans (degIn_le_degree univ v)

/-- A vertex of an 8-clique has a neighbour outside it. -/
theorem out_card_pos (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) {q : V} (hq : q ∈ Q) :
    1 ≤ (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card := by
  have hsub : G.neighborFinset q ⊆ Q.erase q ∪ (univ.filter fun x => x ∉ Q ∧ G.Adj q x) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    by_cases hxQ : x ∈ Q
    · exact mem_union_left _ (mem_erase.mpr ⟨fun e => G.ne_of_adj hx e.symm, hxQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxQ, hx⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (Q.erase q) (univ.filter fun x => x ∉ Q ∧ G.Adj q x)
  have h3 := card_erase_of_mem hq
  have h4 := hQ.2
  have h5 := eight_le_degree g q
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  omega

/-- **At most seven vertices of degree 8 in the normal form.**  If the vertices of degree at most 8
are pairwise adjacent, there are at most seven of them: eight would form an 8-clique whose vertices
each have exactly one outside neighbour, against `low_unique`. -/
theorem low_card_le_seven (g : Minimum G)
    (hlow : ∀ u v, u ≠ v → G.degree u ≤ 8 → G.degree v ≤ 8 → G.Adj u v) :
    (univ.filter fun v => G.degree v ≤ 8).card ≤ 7 := by
  by_contra hcon
  have h8 : 8 ≤ (univ.filter fun v => G.degree v ≤ 8).card := by omega
  obtain ⟨L, hLsub, hLc⟩ := exists_subset_card_eq h8
  have hL : G.IsNClique 8 L := by
    refine ⟨fun a ha b hb hab => ?_, hLc⟩
    exact hlow a b hab (mem_filter.mp (hLsub (mem_coe.mp ha))).2
      (mem_filter.mp (hLsub (mem_coe.mp hb))).2
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := one_lt_card.mp (by omega : 1 < L.card)
  have hone : ∀ q ∈ L, ∃ x, (univ.filter fun x => x ∉ L ∧ G.Adj q x) = {x} := by
    intro q hq
    have hpos := out_card_pos g hL hq
    have hsub : L.erase q ∪ (univ.filter fun x => x ∉ L ∧ G.Adj q x) ⊆ G.neighborFinset q := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases mem_union.mp hx with h | h
      · exact hL.1 (mem_coe.mpr hq) (mem_coe.mpr (mem_erase.mp h).2)
          (fun e => (mem_erase.mp h).1 e.symm)
      · exact (mem_filter.mp h).2.2
    have hdisj : Disjoint (L.erase q) (univ.filter fun x => x ∉ L ∧ G.Adj q x) := by
      rw [disjoint_left]
      intro x hx hx'
      exact (mem_filter.mp hx').2.1 (mem_erase.mp hx).2
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hq, hLc,
      SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h2 : G.degree q ≤ 8 := (mem_filter.mp (hLsub hq)).2
    exact card_eq_one.mp (by omega)
  obtain ⟨x₁, o₁⟩ := hone q₁ hq₁
  obtain ⟨x₂, o₂⟩ := hone q₂ hq₂
  exact hne (low_unique g hL hq₁ hq₂ o₁ o₂)

/-- **Normal form with a count.**  Above any minimum-order counterexample on the same vertices there
is one in which the vertices of degree below 9 are pairwise adjacent and number at most seven. -/
theorem exists_nearly_regular (g : Minimum G) :
    ∃ (G' : SimpleGraph V) (_ : DecidableRel G'.Adj), Minimum G' ∧ G ≤ G' ∧
      (∀ u v, u ≠ v → G'.degree u ≤ 8 → G'.degree v ≤ 8 → G'.Adj u v) ∧
      (univ.filter fun v => G'.degree v ≤ 8).card ≤ 7 := by
  obtain ⟨G', inst, hmin, hle, hlow⟩ := exists_low_clique g
  exact ⟨G', inst, hmin, hle, hlow, low_card_le_seven hmin hlow⟩

/-! ### Subgraphs on the same vertices, and cliques that meet an 8-clique -/

/-- **A spanning subgraph of a minimum-order counterexample that is not 8-colourable is itself a
minimum-order counterexample.**  So every theorem about minimum-order counterexamples applies to it;
read the other way, a spanning subgraph that violates such a theorem is 8-colourable. -/
theorem minimum_of_le (g : Minimum G) {G' : SimpleGraph V} [DecidableRel G'.Adj] (hle : G' ≤ G)
    (hbad : ¬ G'.Colorable 8) : Minimum G' := by
  have hdeg : ∀ w, G'.degree w ≤ 9 := by
    intro w
    have hsub : G'.neighborFinset w ⊆ G.neighborFinset w := by
      intro t ht
      rw [SimpleGraph.mem_neighborFinset] at ht
      rw [SimpleGraph.mem_neighborFinset]
      exact hle ht
    have h1 := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact h1.trans (g.degree_le w)
  have hfree : G'.CliqueFree 9 := by
    intro K hK
    exact g.cliqueFree K ⟨fun a ha b hb hab => hle (hK.1 ha hb hab), hK.2⟩
  exact { degree_le := hdeg, cliqueFree := hfree, not_colorable := hbad, fewest := g.fewest }

/-- **A clique that meets an 8-clique `Q` and is not contained in it has at most three vertices.** -/
theorem clique_meets_eight (g : Minimum G) {Q S : Finset V} (hQ : G.IsNClique 8 Q)
    (hS : G.IsClique (S : Set V)) {q x : V} (hq : q ∈ S) (hqQ : q ∈ Q) (hx : x ∈ S)
    (hxQ : x ∉ Q) : S.card ≤ 3 := by
  have hone : ∀ t ∈ S, t ∈ Q → t = q := by
    intro t ht htQ
    by_contra hne
    have hsub : ({q, t} : Finset V) ⊆ Q.filter fun y => G.Adj x y := by
      intro y hy
      rcases mem_insert.mp hy with h | h
      · rw [h]
        exact mem_filter.mpr ⟨hqQ, hS (mem_coe.mpr hx) (mem_coe.mpr hq)
          (fun e => hxQ (by rw [e]; exact hqQ))⟩
      · rw [mem_singleton.mp h]
        exact mem_filter.mpr ⟨htQ, hS (mem_coe.mpr hx) (mem_coe.mpr ht)
          (fun e => hxQ (by rw [e]; exact htQ))⟩
    have h1 := card_le_card hsub
    have h2 : ({q, t} : Finset V).card = 2 := card_pair (fun e => hne e.symm)
    have h3 := le_one_of_eight g hQ hxQ
    omega
  have hsub : S ⊆ insert q (univ.filter fun y => y ∉ Q ∧ G.Adj q y) := by
    intro t ht
    by_cases htQ : t ∈ Q
    · rw [hone t ht htQ]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, htQ,
        hS (mem_coe.mpr hq) (mem_coe.mpr ht) (fun e => htQ (by rw [← e]; exact hqQ))⟩)
  have h1 := card_le_card hsub
  have h2 := card_insert_le q (univ.filter fun y => y ∉ Q ∧ G.Adj q y)
  have h3 := out_card_le g.degree_le hQ hqQ
  omega

/-- A 7-clique lies inside a given 8-clique or is disjoint from it. -/
theorem seven_inside_or_disjoint (g : Minimum G) {Q S : Finset V} (hQ : G.IsNClique 8 Q)
    (hS : G.IsNClique 7 S) : S ⊆ Q ∨ Disjoint S Q := by
  by_cases hsub : S ⊆ Q
  · exact Or.inl hsub
  · refine Or.inr ?_
    rw [disjoint_left]
    intro q hq hqQ
    obtain ⟨x, hx, hxQ⟩ := not_subset.mp hsub
    have h := clique_meets_eight g hQ hS.1 hq hqQ hx hxQ
    have h7 := hS.2
    omega

/-- **A 7-clique outside an 8-clique, or two clique edges that cannot both be spared.**  Let `Q` be an
8-clique and `q₁q₂`, `q₃q₄` two disjoint edges of it, and let `G'` be a spanning subgraph of `G`
without these two edges.  Either some 7-clique of `G` is disjoint from `Q`, or `G'` is 8-colourable. -/
theorem exterior_seven_or_colorable (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    {q₁ q₂ q₃ q₄ : V} (h₁ : q₁ ∈ Q) (h₂ : q₂ ∈ Q) (h₃ : q₃ ∈ Q) (h₄ : q₄ ∈ Q)
    (d12 : q₁ ≠ q₂) (d34 : q₃ ≠ q₄) (d13 : q₁ ≠ q₃) (d14 : q₁ ≠ q₄) (d23 : q₂ ≠ q₃)
    (d24 : q₂ ≠ q₄) {G' : SimpleGraph V} [DecidableRel G'.Adj] (hle : G' ≤ G)
    (n12 : ¬ G'.Adj q₁ q₂) (n34 : ¬ G'.Adj q₃ q₄) :
    (∃ S, G.IsNClique 7 S ∧ Disjoint S Q) ∨ G'.Colorable 8 := by
  by_cases hcol : G'.Colorable 8
  · exact Or.inr hcol
  · refine Or.inl ?_
    have g' := minimum_of_le g hle hcol
    obtain ⟨S, hS⟩ := minimum_seven g'
    have hSG : G.IsNClique 7 S := ⟨fun a ha b hb hab => hle (hS.1 ha hb hab), hS.2⟩
    refine ⟨S, hSG, ?_⟩
    rcases seven_inside_or_disjoint g hQ hSG with hsub | hd
    · exfalso
      have hmiss : (Q \ S).card = 1 := by
        have e1 := card_sdiff_add_card_eq_card hsub
        have e2 := hQ.2
        have e3 := hS.2
        omega
      by_cases c1 : q₁ ∈ S ∧ q₂ ∈ S
      · exact n12 (hS.1 (mem_coe.mpr c1.1) (mem_coe.mpr c1.2) d12)
      · by_cases c2 : q₃ ∈ S ∧ q₄ ∈ S
        · exact n34 (hS.1 (mem_coe.mpr c2.1) (mem_coe.mpr c2.2) d34)
        · obtain ⟨a, haQ, haS, ha⟩ : ∃ a, a ∈ Q ∧ a ∉ S ∧ (a = q₁ ∨ a = q₂) := by
            by_cases h : q₁ ∈ S
            · exact ⟨q₂, h₂, fun h' => c1 ⟨h, h'⟩, Or.inr rfl⟩
            · exact ⟨q₁, h₁, h, Or.inl rfl⟩
          obtain ⟨b, hbQ, hbS, hb⟩ : ∃ b, b ∈ Q ∧ b ∉ S ∧ (b = q₃ ∨ b = q₄) := by
            by_cases h : q₃ ∈ S
            · exact ⟨q₄, h₄, fun h' => c2 ⟨h, h'⟩, Or.inr rfl⟩
            · exact ⟨q₃, h₃, h, Or.inl rfl⟩
          have hab : a ≠ b := by
            rcases ha with e | e <;> rcases hb with e' | e'
            · rw [e, e']
              exact d13
            · rw [e, e']
              exact d14
            · rw [e, e']
              exact d23
            · rw [e, e']
              exact d24
          have h2 : 1 < (Q \ S).card := one_lt_card.mpr
            ⟨a, mem_sdiff.mpr ⟨haQ, haS⟩, b, mem_sdiff.mpr ⟨hbQ, hbS⟩, hab⟩
          omega
    · exact hd

end BK9.Reverse.Eight
