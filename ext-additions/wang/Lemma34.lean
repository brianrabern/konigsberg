import Wang.Holes
import Wang.Exceptions
import Wang.Overlap
import Wang.Multiple

/-!
# Lemma 3.4 of Wang's preprint, stated in its own terms

Hongyang Wang, "A proof of the Borodin–Kostochka conjecture" (arXiv:2612.33470v1), Lemma 3.4, concerns
a primary state with a vacancy `v` whose completion `D = Y + v` contains a five-clique `F`.

Dictionary.

* The two sides are `Y` and `X`; `Primary G Y X` says the state minimises
  `α(Y) + α(X) + 5·(number of vacancies)` over all pairs of disjoint sides without five-cliques, and
  `Hole Y X v` says `v` is a vacancy.
* `α(S)` is `cost G S`: the number of edges of `G[S]` plus the number of components of `G[S]` that are
  trees of four-cliques (`Tree`, `counted` in `Wang/Trees.lean`). Wang defines `α` as a maximum over
  packings of four-cliques and proves `α = e + t` in his Lemma 3.1; here `e + t` is the definition, and
  Lemma 3.1 itself is not proved.
* `marginal G D w` is his `m_D(w) = α(D) − α(D − w)`.
* `Movable G Y v w` is his "`w` is movable": `D − w` has no five-clique and `m_D(w) ≥ m_D(v)`.
  `Alternative G Y v w` is a movable `w ≠ v`.
* `degIn G Y v` is `d_Y(v)`, and `anchors G Y v` is the set of neighbours of `v` in `Y`.
* `bound` is the degree bound of the host graph. That the host is a smallest counterexample is not used.

His "red pack" (a pack of the greatest maximising packing) has no counterpart, since there are no
packings here; part (1) states the property he attaches to it, that `F − v` meets no other four-clique
of `Y`.

**Which potential.** The first Lean proof (`Proof/Partition`) uses a slightly different potential: it
counts a tree of four-cliques only if every one of its four-cliques lies in a five-clique of the graph.
The files in this folder other than this one are copies of fifteen files of `Proof/Partition` with that
condition removed (`make_fork.py`), so that `cost` here is Wang's `e + t`. No proof in those files used
the condition.

The three parts are derived from the copied lemmas (`Unique`, `Exceptions`, `Overlap`, `Multiple`).
The bound `(5)` on the five marginals in his proof corresponds to `charge_formula` in `Wang/Charge.lean`,
which those lemmas use.
-/

namespace BK9.V3.WangPartition.Lemma34

open Finset

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y F F' : Finset V} {v w : V}

/-- Wang's marginal `m_D(w) = α(D) − α(D − w)`. -/
noncomputable def marginal (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) (w : V) : ℤ :=
  (cost G D : ℤ) - (cost G (D.erase w) : ℤ)

/-- `w` is movable in the completion `Y + v`: deleting it leaves no five-clique, and its marginal is
at least that of `v`. -/
structure Movable (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (v w : V) : Prop where
  free : Free G ((insert v Y).erase w)
  marginal_le : marginal G (insert v Y) v ≤ marginal G (insert v Y) w

/-- An alternative is a movable vertex other than the vacancy. -/
structure Alternative (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (v w : V) : Prop where
  ne : w ≠ v
  movable : Movable G Y v w

variable [Fintype V]

/-- If the five-clique is unique and inserting `v` costs at most four, every other member is an
alternative. -/
theorem alternatives_of_small (h : Primary G Y X) (hv : Hole Y X v)
    (u : Unique G (insert v Y) F) (small : cost G (insert v Y) ≤ cost G Y + 4)
    (hw : w ∈ F) (ne : w ≠ v) : Alternative G Y v w := by
  have e0 : (insert v Y).erase v = Y := erase_insert hv.1
  have e := (h.ordinary_exchange hv u small hw).1
  refine ⟨ne, ⟨u.release hw, ?_⟩⟩
  simp only [marginal, e0, e, le_refl]

/-- **Wang, Lemma 3.4(1).** If `d_Y(v) = 4`, all four other members of `F` are alternatives, and
`F − v` is a four-clique of `Y` meeting no other four-clique there. -/
theorem part1 (h : Primary G Y X) (hv : Hole Y X v) (bound : ∀ u, G.degree u ≤ 9)
    (sub : F ⊆ insert v Y) (five : G.IsNClique 5 F) (deg : degIn G Y v = 4) :
    (∀ w ∈ F, w ≠ v → Alternative G Y v w) ∧
      G.IsNClique 4 (F.erase v) ∧ F.erase v ⊆ Y ∧
      ∀ P ⊆ Y, G.IsNClique 4 P → ¬ Disjoint P (F.erase v) → P = F.erase v := by
  obtain ⟨Q, u, small⟩ := h.four_ordinary hv (bound v) deg
  have eq : F = Q := u.only F sub five
  have uF : Unique G (insert v Y) F := ⟨sub, five, fun A sa ha => (u.only A sa ha).trans eq.symm⟩
  have vf : v ∈ F := five_mem h.left sub five
  refine ⟨fun w hw ne => alternatives_of_small h hv uF small hw ne, ?_, ?_, ?_⟩
  · have q := five.erase_of_mem vf
    simpa using q
  · intro z hz
    exact (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
  · intro P ps p4 meet
    exact h.nonoverlap hv bound uF (Or.inl small) ps p4 meet

/-- **Wang, Lemma 3.4(2).** If `F` is the only five-clique of the completion, there is an alternative;
and if `m_D(v) < 5`, all four other members of `F` are alternatives. (His hypothesis `d_Y(v) = 5` is
not needed.) -/
theorem part2 (h : Primary G Y X) (hv : Hole Y X v) (bound : ∀ u, G.degree u ≤ 9)
    (u : Unique G (insert v Y) F) :
    (∃ w ∈ F, Alternative G Y v w) ∧
      (marginal G (insert v Y) v < 5 → ∀ w ∈ F, w ≠ v → Alternative G Y v w) := by
  have e0 : (insert v Y).erase v = Y := erase_insert hv.1
  have gain := h.activation_gain hv u.no
  have up := h.hole_upper (bound v) hv
  constructor
  · by_cases small : cost G (insert v Y) ≤ cost G Y + 4
    · have c5 := u.five.card_eq
      obtain ⟨w, hw, ne⟩ := exists_mem_ne (show 1 < F.card by omega) v
      exact ⟨w, hw, alternatives_of_small h hv u small hw ne⟩
    · have big : cost G (insert v Y) = cost G Y + 5 := by omega
      obtain ⟨w, hw, eq⟩ := h.second_release hv (bound v) u big
      have hw' := mem_erase.mp hw
      refine ⟨w, hw'.2, ⟨hw'.1, ⟨u.release hw'.2, ?_⟩⟩⟩
      simp only [marginal, e0]
      omega
  · intro lt w hw ne
    refine alternatives_of_small h hv u ?_ hw ne
    simp only [marginal, e0] at lt
    omega

/-- **Wang, Lemma 3.4(3).** If the completion has two different five-cliques `F`, `F'`, then `v` has
exactly five neighbours on `Y` and with them forms `F ∪ F'`; the two cliques share four vertices and
their two remaining vertices are not adjacent, so the six vertices induce `K₆` less an edge; no other
five-clique occurs; and all four common vertices, `v` among them, are movable of degree five in the
completion. -/
theorem part3 (h : Primary G Y X) (hv : Hole Y X v) (bound : ∀ u, G.degree u ≤ 9)
    (sub : F ⊆ insert v Y) (sub' : F' ⊆ insert v Y)
    (five : G.IsNClique 5 F) (five' : G.IsNClique 5 F') (ne : F ≠ F') :
    (degIn G Y v = 5 ∧ F ∪ F' = insert v (anchors G Y v)) ∧
      ((F ∩ F').card = 4 ∧ ∃ a b, F \ F' = {a} ∧ F' \ F = {b} ∧ ¬ G.Adj a b) ∧
      (∀ R ⊆ insert v Y, G.IsNClique 5 R → R = F ∨ R = F') ∧
      (v ∈ F ∩ F' ∧ ∀ w ∈ F ∩ F', Movable G Y v w ∧ degIn G (insert v Y) w = 5) := by
  have e0 : (insert v Y).erase v = Y := erase_insert hv.1
  have up := h.hole_upper (bound v) hv
  have six := multiple_six h.left up sub sub' five five' ne
  have vF : v ∈ F := five_mem h.left sub five
  have vF' : v ∈ F' := five_mem h.left sub' five'
  have f5 := five.card_eq
  have f5' := five'.card_eq
  refine ⟨⟨?_, six.2.2⟩, ⟨six.1, ?_⟩, ?_, mem_inter.mpr ⟨vF, vF'⟩, ?_⟩
  · -- five neighbours
    have c6 : (insert v (anchors G Y v)).card = 6 := by
      rw [← six.2.2]
      exact six.2.1
    have le := card_insert_le v (anchors G Y v)
    unfold degIn at up ⊢
    omega
  · -- K6 less an edge
    have s1 := card_sdiff_add_card_inter F F'
    have s2 := card_sdiff_add_card_inter F' F
    rw [inter_comm F' F] at s2
    have c4 := six.1
    obtain ⟨a, ha⟩ := card_eq_one.mp (show (F \ F').card = 1 by omega)
    obtain ⟨b, hb⟩ := card_eq_one.mp (show (F' \ F).card = 1 by omega)
    refine ⟨a, b, ha, hb, ?_⟩
    intro adj
    have bm : b ∈ F' \ F := by
      rw [hb]
      exact mem_singleton_self b
    have bF' : b ∈ F' := (mem_sdiff.mp bm).1
    have bF : b ∉ F := (mem_sdiff.mp bm).2
    have adjb : ∀ z ∈ F.erase v, G.Adj b z := by
      intro z hz
      have zF : z ∈ F := (mem_erase.mp hz).2
      by_cases zF' : z ∈ F'
      · exact five'.isClique bF' zF' (fun e => bF (by rw [e]; exact zF))
      · have zm : z ∈ F \ F' := mem_sdiff.mpr ⟨zF, zF'⟩
        rw [ha] at zm
        have za : z = a := mem_singleton.mp zm
        rw [za]
        exact adj.symm
    have nb : b ∉ F.erase v := fun hb' => bF (mem_erase.mp hb').2
    have clique : G.IsClique (↑(insert b (F.erase v)) : Set V) := by
      intro p hp q hq pq
      rw [mem_coe, mem_insert] at hp hq
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · exact (pq (hp.trans hq.symm)).elim
      · rw [hp]
        exact adjb q hq
      · rw [hq]
        exact (adjb p hp).symm
      · exact five.isClique (mem_erase.mp hp).2 (mem_erase.mp hq).2 pq
    have c1 := card_insert_of_notMem nb
    have c2 := card_erase_of_mem vF
    have size : (insert b (F.erase v)).card = 5 := by omega
    have inY : insert b (F.erase v) ⊆ Y := by
      intro z hz
      rcases mem_insert.mp hz with e | hz
      · rw [e]
        exact (mem_insert.mp (sub' bF')).resolve_left (fun e' => bF (by rw [e']; exact vF))
      · exact (mem_insert.mp (sub (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
    exact h.left _ inY ⟨clique, size⟩
  · -- precisely two five-cliques
    intro R rs r5
    by_cases e : R = F
    · exact Or.inl e
    right
    have ne' : F ≠ R := fun e' => e e'.symm
    have six' := multiple_six h.left up sub rs five r5 ne'
    have un : F ∪ R = F ∪ F' := six'.2.2.trans six.2.2.symm
    have cap : ∀ y, y ∈ F ∩ R ↔ y ∈ F ∩ F' := fun y =>
      (multiple_release_iff (y := y) h.left up sub rs five r5 ne').symm.trans
        (multiple_release_iff (y := y) h.left up sub sub' five five' ne)
    have rsub : R ⊆ F' := by
      intro z hz
      by_cases zf : z ∈ F
      · exact (mem_inter.mp ((cap z).mp (mem_inter.mpr ⟨zf, hz⟩))).2
      · have zu : z ∈ F ∪ F' := by
          rw [← un]
          exact mem_union_right F hz
        exact (mem_union.mp zu).resolve_left zf
    exact eq_of_subset_of_card_le rsub (f5'.trans r5.card_eq.symm).le
  · -- the four common members are movable of degree five
    intro w hw
    obtain ⟨_, cB, cw, dw, _⟩ := h.multiple_exchange hv bound sub sub' five five' ne hw
    refine ⟨⟨(multiple_release_iff h.left up sub sub' five five' ne).mpr hw, ?_⟩, dw⟩
    simp only [marginal, e0]
    omega

end BK9.V3.WangPartition.Lemma34
