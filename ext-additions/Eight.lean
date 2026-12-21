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

end BK9.Reverse.Eight
