/-
The K6-producing lemmas of the K2-club step (`docs/K2_HAND.md`), in snapshot form.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.  Core Lean only (no
mathlib import), so it also compiles standalone; the same text is `lean/BK/Witness.lean` in the
bkdb repository.  `docs/K2_HAND.md` below is a file of that repository.

A *view* (`View adj C0 C1 C2 u`) is one moment of the argument seen from one vertex: `u` is
uncoloured and the other vertices are covered by three sets `P0`, `P1`, `P2` with proper colourings
in `C0`, `C1`, `C2`.  In the notes `P0`, `P1` are the 3-parts and `P2` is the bipartite part; here
`P0` is simply "the 3-part the lemma looks at", so a view may name either 3-part `P0`.
`NoCol adj (C0 ⊕ C1 ⊕ C2)` says that the graph has no proper colouring with those colours
(8 colours for `Fin 3`, `Fin 3`, `Fin 2`).  Every lemma below is colouring only: no minimality.

Tools.
* `View.join`     (J) = Lemma 6(a) with the count: a view with at most four neighbours in `P0`,
                  two of them in a K3 that is a whole component of `P0`, is adjacent to the third.
* `View.pair`     (P) Pairing: a view whose neighbours in `P2` are among `e, y`, where `{e, v}` is a
                  whole component of `P2`, is adjacent to `v`.
* `View.six_Sb`   6-S(b): the vertex `a` of a K2 component `{a, b}` of `P2` can change places with
                  the view; hence `a` is adjacent to the third vertex of a K3 component of `P0`.

K6 lemmas (the hypotheses are static adjacencies read off the history, plus views).
* `lemma_S`       Lemma S, the witness lemma.
* `lemma_S'`      Lemma S′.
* `lemma_K`       Lemma K (K2 ∨ K4).
* `lemma_X`       Lemma X and Lemma X2 (a triangle of views against a club).
* `lemma_D4`      the K6 behind D4.
* `Proofs.lean` has `not_cliqueFree_six_of_isK6` and `lemma_S_simpleGraph` (mathlib side).

NOT here: that the views exist with these properties.  That is the move sequence (clubs, each
vertex moves once, the rules), Lemma 4 under the size-first potential (in particular "exactly three
neighbours in a 3-part form a K3 whole component" and the counts 3 + 4 + 2), and the case analysis
of `docs/K2_HAND.md` §2–§3c that produces the hypotheses of these lemmas in every case.
-/
import Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas.Proofs

namespace Konigsberg.Areas.Coloring.Mozhan

open Classical
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

variable {V : Type}

/-- The graph has no proper colouring with colours in `C`. -/
def NoCol (adj : V → V → Prop) (C : Type) : Prop :=
  ¬ ∃ c : V → C, ∀ a b, adj a b → c a ≠ c b

/-- One moment seen from the vertex `u`: `u` uncoloured, the rest covered by three properly
coloured sets. -/
structure View (adj : V → V → Prop) (C0 C1 C2 : Type) (u : V) where
  P0 : V → Prop
  P1 : V → Prop
  P2 : V → Prop
  cover : ∀ z, z = u ∨ P0 z ∨ P1 z ∨ P2 z
  hu0 : ¬ P0 u
  hu2 : ¬ P2 u
  c0 : V → C0
  c1 : V → C1
  c2 : V → C2
  h0 : ProperOn adj P0 c0
  h1 : ProperOn adj P1 c1
  h2 : ProperOn adj P2 c2

variable {adj : V → V → Prop} {C0 C1 C2 : Type} {u : V}

/-- `{x1, x2, x3}` is a triangle and a whole component of `P0`. -/
def View.IsClub (w : View adj C0 C1 C2 u) (x1 x2 x3 : V) : Prop :=
  w.P0 x1 ∧ w.P0 x2 ∧ w.P0 x3 ∧ adj x1 x2 ∧ adj x1 x3 ∧ adj x2 x3 ∧
  ∀ z t, w.P0 z → w.P0 t → (z = x1 ∨ z = x2 ∨ z = x3) → ¬ (t = x1 ∨ t = x2 ∨ t = x3) → ¬ adj z t

/-- The view has at most four neighbours in `P0`. -/
def View.Deg0Le4 (w : View adj C0 C1 C2 u) : Prop :=
  ∃ z1 z2 z3 z4 : V, ∀ z, w.P0 z → adj u z → z = z1 ∨ z = z2 ∨ z = z3 ∨ z = z4

/-- `{d, d'}` is a whole component of `P2` (no edge from it to the rest of `P2`). -/
def View.IsEdgeComp (w : View adj C0 C1 C2 u) (d d' : V) : Prop :=
  w.P2 d ∧ w.P2 d' ∧
  ∀ z t, w.P2 z → w.P2 t → (z = d ∨ z = d') → ¬ (t = d ∨ t = d') → ¬ adj z t

/-- The view has at most two neighbours in `P2`. -/
def View.Deg2Le2 (w : View adj C0 C1 C2 u) : Prop :=
  ∃ y1 y2 : V, ∀ z, w.P2 z → adj u z → z = y1 ∨ z = y2

/-- Six vertices that are pairwise adjacent. -/
def IsK6 (adj : V → V → Prop) (a b c d e f : V) : Prop :=
  adj a b ∧ adj a c ∧ adj a d ∧ adj a e ∧ adj a f ∧ adj b c ∧ adj b d ∧ adj b e ∧ adj b f ∧
  adj c d ∧ adj c e ∧ adj c f ∧ adj d e ∧ adj d f ∧ adj e f

/-! ### Counting: two known members of a list of four leave two -/

theorem drop4 (z1 z2 z3 z4 x : V) (hx : x = z1 ∨ x = z2 ∨ x = z3 ∨ x = z4) :
    ∃ a b c : V, ∀ z, (z = z1 ∨ z = z2 ∨ z = z3 ∨ z = z4) → z = x ∨ z = a ∨ z = b ∨ z = c := by
  rcases hx with h | h | h | h
  · refine ⟨z2, z3, z4, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inl (e.trans h.symm)
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  · refine ⟨z1, z3, z4, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl (e.trans h.symm)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  · refine ⟨z1, z2, z4, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inl (e.trans h.symm)
    · exact Or.inr (Or.inr (Or.inr e))
  · refine ⟨z1, z2, z3, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inl (e.trans h.symm)

theorem drop3 (a b c x1 x2 : V) (hx : x2 = a ∨ x2 = b ∨ x2 = c) :
    ∃ y y' : V, ∀ z, (z = x1 ∨ z = a ∨ z = b ∨ z = c) → z = x1 ∨ z = x2 ∨ z = y ∨ z = y' := by
  rcases hx with h | h | h
  · refine ⟨b, c, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl (e.trans h.symm))
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  · refine ⟨a, c, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl (e.trans h.symm))
    · exact Or.inr (Or.inr (Or.inr e))
  · refine ⟨a, b, ?_⟩
    intro z hz
    rcases hz with e | e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inl (e.trans h.symm))

theorem two_of_four (z1 z2 z3 z4 x1 x2 : V)
    (hx1 : x1 = z1 ∨ x1 = z2 ∨ x1 = z3 ∨ x1 = z4)
    (hx2 : x2 = z1 ∨ x2 = z2 ∨ x2 = z3 ∨ x2 = z4) (hne : x1 ≠ x2) :
    ∃ y y' : V, ∀ z, (z = z1 ∨ z = z2 ∨ z = z3 ∨ z = z4) → z = x1 ∨ z = x2 ∨ z = y ∨ z = y' := by
  obtain ⟨a, b, c, h3⟩ := drop4 z1 z2 z3 z4 x1 hx1
  rcases h3 x2 hx2 with h | h
  · exact absurd h.symm hne
  · obtain ⟨y, y', h2⟩ := drop3 a b c x1 x2 h
    exact ⟨y, y', fun z hz => h2 z (h3 z hz)⟩

/-! ### (J): Lemma 6(a) with the count -/

/-- **(J).**  A view with at most four neighbours in `P0`, adjacent to two vertices of a K3 that
is a whole component of `P0`, is adjacent to the third. -/
theorem View.join (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (w : View adj C0 C1 C2 u) (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (x1 x2 x3 : V) (hclub : w.IsClub x1 x2 x3) (hdeg : w.Deg0Le4)
    (hu1 : adj u x1) (hu2 : adj u x2) : adj u x3 := by
  unfold NoCol at hno
  obtain ⟨hx1, hx2, hx3, h12, h13, h23, hcomp⟩ := hclub
  obtain ⟨z1, z2, z3, z4, hz⟩ := hdeg
  have hne : x1 ≠ x2 := by
    intro h
    rw [h] at h12
    exact irrefl x2 h12
  obtain ⟨y, y', hy⟩ := two_of_four z1 z2 z3 z4 x1 x2 (hz x1 hx1 hu1) (hz x2 hx2 hu2) hne
  exact lemma_6a adj symm irrefl w.P0 w.P1 w.P2 u w.cover w.c0 w.h0 w.c1 w.h1 w.c2 w.h2
    x1 x2 x3 y y' hx1 hx2 hx3 h12 h13 h23 hcomp w.hu0
    (fun z hz0 hT huz => by
      rcases hy z (hz z hz0 huz) with h | h | h | h
      · exact absurd (Or.inl h) hT
      · exact absurd (Or.inr (Or.inl h)) hT
      · exact Or.inl h
      · exact Or.inr h) hno

/-! ### (P): Pairing -/

theorem swap_left {C : Type} (a b : C) : swap a b a = b := by
  unfold swap
  rw [if_pos rfl]

/-- `u` gets `m`; inside the block `D` the colours `a` and `b` are exchanged. -/
noncomputable def recolourD {C : Type} (c : V → C) (D : V → Prop) (u : V) (m a b : C) (z : V) : C :=
  if z = u then m else if D z then swap a b (c z) else c z

/-- If `P` splits into a block `D` and the rest with no edge between them, and `u` has at most
one neighbour in each, then `P + u` has a proper colouring (two colours exist). -/
theorem extend_pair {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P D : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (hsplit : ∀ z t, P z → P t → D z → ¬ D t → ¬ adj z t)
    (u y1 y2 : V) (hu : ¬ P u)
    (hin : ∀ z, P z → D z → adj u z → z = y1)
    (hout : ∀ z, P z → ¬ D z → adj u z → z = y2)
    (k k' : C) (hk : k ≠ k') :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' := by
  have hm : ∃ m : C, m ≠ c y2 := by
    by_cases h : k = c y2
    · exact ⟨k', fun h' => hk (h.trans h'.symm)⟩
    · exact ⟨k, h⟩
  obtain ⟨m, hm⟩ := hm
  have key : ∀ z, P z → adj u z → recolourD c D u m (c y1) (c y2) z ≠ m := by
    intro z hz huz
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    unfold recolourD
    rw [if_neg hzu]
    by_cases hD : D z
    · rw [if_pos hD, hin z hz hD huz, swap_left]
      exact fun e => hm e.symm
    · rw [if_neg hD, hout z hz hD huz]
      exact fun e => hm e.symm
  have hcu : recolourD c D u m (c y1) (c y2) u = m := by
    unfold recolourD
    rw [if_pos rfl]
  refine ⟨recolourD c D u m (c y1) (c y2), ?_⟩
  unfold ProperOn
  intro a b ha hb hab
  by_cases hau : a = u
  · by_cases hbu : b = u
    · rw [hau, hbu] at hab
      exact absurd hab (irrefl u)
    · have hPb : P b := hb.resolve_right hbu
      rw [hau] at hab
      rw [hau, hcu]
      exact fun e => key b hPb hab e.symm
  · have hPa : P a := ha.resolve_right hau
    by_cases hbu : b = u
    · rw [hbu] at hab
      rw [hbu, hcu]
      exact key a hPa (symm a u hab)
    · have hPb : P b := hb.resolve_right hbu
      unfold recolourD
      rw [if_neg hau, if_neg hbu]
      by_cases hDa : D a
      · by_cases hDb : D b
        · rw [if_pos hDa, if_pos hDb]
          exact fun e => hc a b hPa hPb hab (swap_inj (c y1) (c y2) (c a) (c b) e)
        · exact absurd hab (hsplit a b hPa hPb hDa hDb)
      · by_cases hDb : D b
        · exact absurd (symm a b hab) (hsplit b a hPb hPa hDb hDa)
        · rw [if_neg hDa, if_neg hDb]
          exact hc a b hPa hPb hab

/-- **(P), Pairing.**  If the neighbours of the view in `P2` are among `e, y` and `{e, v}` is a
whole component of `P2`, then the view is adjacent to `v`. -/
theorem View.pair (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (w : View adj C0 C1 C2 u) (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (k k' : C2) (hk : k ≠ k') (e v y : V) (hD : w.IsEdgeComp e v)
    (hdeg : ∀ z, w.P2 z → adj u z → z = e ∨ z = y) : adj u v := by
  unfold NoCol at hno
  apply Classical.byContradiction
  intro huv
  obtain ⟨_, _, hcomp⟩ := hD
  obtain ⟨c2', h2'⟩ := extend_pair adj symm irrefl w.P2 (fun z => z = e ∨ z = v) w.c2 w.h2
    hcomp u e y w.hu2
    (fun z _ hDz huz => by
      rcases hDz with h | h
      · exact h
      · rw [h] at huz
        exact absurd huz huv)
    (fun z hz hDz huz => by
      rcases hdeg z hz huz with h | h
      · exact absurd (Or.inl h) hDz
      · exact h) k k' hk
  apply hno
  apply assemble adj w.P0 w.P1 (fun z => w.P2 z ∨ z = u) ?_ w.c0 w.h0 w.c1 w.h1 c2' h2'
  intro z
  rcases w.cover z with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem View.IsEdgeComp.symm {w : View adj C0 C1 C2 u} {d d' : V} (h : w.IsEdgeComp d d') :
    w.IsEdgeComp d' d := by
  obtain ⟨hd, hd', hcomp⟩ := h
  exact ⟨hd', hd, fun z t hz ht hDz hDt => hcomp z t hz ht hDz.symm (fun h => hDt h.symm)⟩

/-- Pairing for a view with at most two neighbours in `P2`, one of them `d`. -/
theorem View.pair_of_adj (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (w : View adj C0 C1 C2 u) (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (k k' : C2) (hk : k ≠ k') (d d' : V) (hD : w.IsEdgeComp d d') (hdeg : w.Deg2Le2)
    (h : adj u d) : adj u d' := by
  obtain ⟨y1, y2, hy⟩ := hdeg
  rcases hy d hD.1 h with hd | hd
  · exact w.pair symm irrefl hno k k' hk d d' y2 hD (fun z hz huz => by
      rcases hy z hz huz with h1 | h1
      · exact Or.inl (h1.trans hd.symm)
      · exact Or.inr h1)
  · exact w.pair symm irrefl hno k k' hk d d' y1 hD (fun z hz huz => by
      rcases hy z hz huz with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (h1.trans hd.symm))

/-! ### 6-S(b): the view changes places with a vertex of a K2 component -/

/-- `u` gets `m`, the isolated vertex `b` gets `n`. -/
noncomputable def recolourI {C : Type} (c : V → C) (u b : V) (m n : C) (z : V) : C :=
  if z = u then m else if z = b then n else c z

/-- If `b` has no neighbour in `P` and the neighbours of `u` in `P` are among `b, t`, then
`P + u` has a proper colouring (two colours exist). -/
theorem extend_isolated {C : Type} (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (P : V → Prop) (c : V → C) (hc : ProperOn adj P c)
    (u b t : V) (hu : ¬ P u) (hb : ∀ z, P z → ¬ adj b z)
    (hnb : ∀ z, P z → adj u z → z = b ∨ z = t) (k k' : C) (hk : k ≠ k') :
    ∃ c' : V → C, ProperOn adj (fun z => P z ∨ z = u) c' := by
  have hm : ∃ m : C, m ≠ c t := by
    by_cases h : k = c t
    · exact ⟨k', fun h' => hk (h.trans h'.symm)⟩
    · exact ⟨k, h⟩
  obtain ⟨m, hm⟩ := hm
  have key : ∀ z, P z → adj u z → recolourI c u b m (c t) z ≠ m := by
    intro z hz huz
    have hzu : z ≠ u := fun h => hu (h ▸ hz)
    unfold recolourI
    rw [if_neg hzu]
    by_cases hzb : z = b
    · rw [if_pos hzb]
      exact fun e => hm e.symm
    · rw [if_neg hzb]
      rcases hnb z hz huz with h | h
      · exact absurd h hzb
      · rw [h]
        exact fun e => hm e.symm
  have hcu : recolourI c u b m (c t) u = m := by
    unfold recolourI
    rw [if_pos rfl]
  refine ⟨recolourI c u b m (c t), ?_⟩
  unfold ProperOn
  intro x y hx hy hxy
  by_cases hxu : x = u
  · by_cases hyu : y = u
    · rw [hxu, hyu] at hxy
      exact absurd hxy (irrefl u)
    · have hPy : P y := hy.resolve_right hyu
      rw [hxu] at hxy
      rw [hxu, hcu]
      exact fun e => key y hPy hxy e.symm
  · have hPx : P x := hx.resolve_right hxu
    by_cases hyu : y = u
    · rw [hyu] at hxy
      rw [hyu, hcu]
      exact key x hPx (symm x u hxy)
    · have hPy : P y := hy.resolve_right hyu
      by_cases hxb : x = b
      · rw [hxb] at hxy
        exact absurd hxy (hb y hPy)
      · by_cases hyb : y = b
        · rw [hyb] at hxy
          exact absurd (symm x b hxy) (hb x hPx)
        · unfold recolourI
          rw [if_neg hxu, if_neg hxb, if_neg hyu, if_neg hyb]
          exact hc x y hPx hPy hxy

/-- **6-S(b), the two colouring steps.**  `{r1, r2, r3}` is a K3 whole component of `P0` (the
active K4 without the view `u`).  In `P2`, after `a` is removed, `b` has no neighbour and the
neighbours of `u` are among `b, t`.  The count of the note is the hypothesis `hcase`: either `a`
has at most two neighbours in `P0` outside the triangle, or `a` has at most two neighbours in `P1`
(which is then impossible).  Conclusion: `a` is adjacent to `r3`. -/
theorem View.six_Sb (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (w : View adj C0 C1 C2 u) (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (k k' : C2) (hk : k ≠ k')
    (j1 j2 j3 : C1) (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3)
    (a b t r1 r2 r3 y y' p p' : V)
    (hclub : w.IsClub r1 r2 r3)
    (ha0 : ¬ w.P0 a) (ha1 : ¬ w.P1 a)
    (hb : ∀ z, w.P2 z → z ≠ a → ¬ adj b z)
    (hu2 : ∀ z, w.P2 z → z ≠ a → adj u z → z = b ∨ z = t)
    (hcase : (∀ z, w.P0 z → ¬ (z = r1 ∨ z = r2 ∨ z = r3) → adj a z → z = y ∨ z = y') ∨
             (∀ z, w.P1 z → adj a z → z = p ∨ z = p')) :
    adj a r3 := by
  unfold NoCol at hno
  obtain ⟨hr1, hr2, hr3, h12, h13, h23, hcomp⟩ := hclub
  have hP2' : ProperOn adj (fun z => w.P2 z ∧ z ≠ a) w.c2 :=
    fun x y hx hy hxy => w.h2 x y hx.1 hy.1 hxy
  obtain ⟨c2', h2'⟩ := extend_isolated adj symm irrefl (fun z => w.P2 z ∧ z ≠ a) w.c2 hP2' u b t
    (fun h => w.hu2 h.1) (fun z hz => hb z hz.1 hz.2) (fun z hz huz => hu2 z hz.1 hz.2 huz) k k' hk
  rcases hcase with hA | hB
  · apply Classical.byContradiction
    intro har3
    obtain ⟨c0', h0'⟩ := extend_colouring adj symm irrefl w.P0 w.c0 w.h0 r1 r2 r3 a y y'
      hr1 hr2 hr3 h12 h13 h23 hcomp ha0 har3 hA
    apply hno
    apply assemble adj (fun z => w.P0 z ∨ z = a) w.P1 (fun z => (w.P2 z ∧ z ≠ a) ∨ z = u) ?_
      c0' h0' w.c1 w.h1 c2' h2'
    intro z
    rcases w.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · by_cases hza : z = a
      · exact Or.inl (Or.inr hza)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hza⟩))
  · obtain ⟨c1', h1'⟩ := extend_le_two adj symm irrefl w.P1 w.c1 w.h1 a p p' ha1 hB
      j1 j2 j3 hj12 hj13 hj23
    exfalso
    apply hno
    apply assemble adj w.P0 (fun z => w.P1 z ∨ z = a) (fun z => (w.P2 z ∧ z ≠ a) ∨ z = u) ?_
      w.c0 w.h0 c1' h1' c2' h2'
    intro z
    rcases w.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · by_cases hza : z = a
      · exact Or.inr (Or.inl (Or.inr hza))
      · exact Or.inr (Or.inr (Or.inl ⟨h, hza⟩))

/-- 6-S(b) as it is used: `{a, b}` is a whole component of `P2` and the view has at most three
neighbours in `P2`, among `a, b, t`. -/
theorem View.six_Sb' (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (w : View adj C0 C1 C2 u) (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (k k' : C2) (hk : k ≠ k')
    (j1 j2 j3 : C1) (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3)
    (a b t r1 r2 r3 y y' p p' : V)
    (hclub : w.IsClub r1 r2 r3) (hD : w.IsEdgeComp a b)
    (ha0 : ¬ w.P0 a) (ha1 : ¬ w.P1 a)
    (hu3 : ∀ z, w.P2 z → adj u z → z = a ∨ z = b ∨ z = t)
    (hcase : (∀ z, w.P0 z → ¬ (z = r1 ∨ z = r2 ∨ z = r3) → adj a z → z = y ∨ z = y') ∨
             (∀ z, w.P1 z → adj a z → z = p ∨ z = p')) :
    adj a r3 := by
  obtain ⟨_, hbP, hcomp⟩ := hD
  refine w.six_Sb symm irrefl hno k k' hk j1 j2 j3 hj12 hj13 hj23 a b t r1 r2 r3 y y' p p'
    hclub ha0 ha1 ?_ ?_ hcase
  · intro z hz hza hbz
    by_cases hzb : z = b
    · rw [hzb] at hbz
      exact irrefl b hbz
    · exact hcomp b z hbP hz (Or.inr rfl) (fun h => h.elim hza hzb) hbz
  · intro z hz hza huz
    rcases hu3 z hz huz with h | h | h
    · exact absurd h hza
    · exact Or.inl h
    · exact Or.inr h

/-! ### The K6 lemmas -/

/-- **Lemma S (the witness lemma), snapshot form.**  `e`, `n`, `g` are the original vertices of the
club R and `r` its arrival at m1 (K4 `{e, n, g, r}`); `w` is its arrival at m2 (K4 `{n, g, r, w}`);
`n` enters the K2 component `{e, v}`.
* `A`: the view of `g` at m2, with `{e, v}` a whole component of `P2` and the neighbours of `g` in
  `P2` among `e, y` (profile (3,4,2));
* `B`: a view of `v` between m1 and m2, in a triangle, with `{n, g, r}` a K3 whole component;
* `Cv`, `Ce`: the views of `v` and `e` after `n` has entered, with `{g, r, w}` a K3 whole component.
Then `{e, v, n, g, r, w}` is a K6. -/
theorem lemma_S (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj (Sum C0 (Sum C1 C2))) (k k' : C2) (hk : k ≠ k')
    (e v n g r w : V)
    (hen : adj e n) (heg : adj e g) (her : adj e r)
    (hng : adj n g) (hnr : adj n r) (hgr : adj g r)
    (hnw : adj n w) (hgw : adj g w) (hrw : adj r w)
    (hev : adj e v) (hnv : adj n v)
    (A : View adj C0 C1 C2 g) (y : V) (hA : A.IsEdgeComp e v)
    (hAdeg : ∀ z, A.P2 z → adj g z → z = e ∨ z = y)
    (B : View adj C0 C1 C2 v) (hB : B.IsClub n g r) (hBdeg : B.Deg0Le4)
    (Cv : View adj C0 C1 C2 v) (hCv : Cv.IsClub g r w) (hCvdeg : Cv.Deg0Le4)
    (Ce : View adj C0 C1 C2 e) (hCe : Ce.IsClub g r w) (hCedeg : Ce.Deg0Le4) :
    IsK6 adj e v n g r w := by
  have hgv : adj g v := A.pair symm irrefl hno k k' hk e v y hA hAdeg
  have hvg : adj v g := symm g v hgv
  have hvn : adj v n := symm n v hnv
  have hvr : adj v r := B.join symm irrefl hno n g r hB hBdeg hvn hvg
  have hvw : adj v w := Cv.join symm irrefl hno g r w hCv hCvdeg hvg hvr
  have hew : adj e w := Ce.join symm irrefl hno g r w hCe hCedeg heg her
  exact ⟨hev, hen, heg, her, hew, hvn, hvg, hvr, hvw, hng, hnr, hnw, hgr, hgw, hrw⟩

/-- **Lemma S′, snapshot form.**  `{e, u1, u2, r}` is the K4 of R at m1, `e` enters the K2
component `{d, d'}`.  `U1`, `U2`: the views of `u1`, `u2` at m1, each with at most two neighbours
in `P2`, one of them in `{d, d'}`, a whole component of `P2`.  `D`, `D'`: the views of `d`, `d'`
in the triangle `{e, d, d'}`, with `{u1, u2, r}` a K3 whole component.  Then
`{d, d'} ∨ {e, u1, u2, r}` is a K6. -/
theorem lemma_S' (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj (Sum C0 (Sum C1 C2))) (k k' : C2) (hk : k ≠ k')
    (d d' e u1 u2 r : V)
    (hdd : adj d d') (hed : adj e d) (hed' : adj e d')
    (heu1 : adj e u1) (heu2 : adj e u2) (her : adj e r)
    (hu12 : adj u1 u2) (hu1r : adj u1 r) (hu2r : adj u2 r)
    (U1 : View adj C0 C1 C2 u1) (hU1 : U1.IsEdgeComp d d') (hU1deg : U1.Deg2Le2)
    (h1 : adj u1 d ∨ adj u1 d')
    (U2 : View adj C0 C1 C2 u2) (hU2 : U2.IsEdgeComp d d') (hU2deg : U2.Deg2Le2)
    (h2 : adj u2 d ∨ adj u2 d')
    (D : View adj C0 C1 C2 d) (hD : D.IsClub u1 u2 r) (hDdeg : D.Deg0Le4)
    (D' : View adj C0 C1 C2 d') (hD' : D'.IsClub u1 u2 r) (hD'deg : D'.Deg0Le4) :
    IsK6 adj d d' e u1 u2 r := by
  have a1 : adj u1 d ∧ adj u1 d' := by
    rcases h1 with h | h
    · exact ⟨h, U1.pair_of_adj symm irrefl hno k k' hk d d' hU1 hU1deg h⟩
    · exact ⟨U1.pair_of_adj symm irrefl hno k k' hk d' d hU1.symm hU1deg h, h⟩
  have a2 : adj u2 d ∧ adj u2 d' := by
    rcases h2 with h | h
    · exact ⟨h, U2.pair_of_adj symm irrefl hno k k' hk d d' hU2 hU2deg h⟩
    · exact ⟨U2.pair_of_adj symm irrefl hno k k' hk d' d hU2.symm hU2deg h, h⟩
  have hdu1 : adj d u1 := symm u1 d a1.1
  have hdu2 : adj d u2 := symm u2 d a2.1
  have hd'u1 : adj d' u1 := symm u1 d' a1.2
  have hd'u2 : adj d' u2 := symm u2 d' a2.2
  have hdr : adj d r := D.join symm irrefl hno u1 u2 r hD hDdeg hdu1 hdu2
  have hd'r : adj d' r := D'.join symm irrefl hno u1 u2 r hD' hD'deg hd'u1 hd'u2
  exact ⟨hdd, symm e d hed, hdu1, hdu2, hdr, symm e d' hed', hd'u1, hd'u2, hd'r,
    heu1, heu2, her, hu12, hu1r, hu2r⟩

/-- **Lemma K (K2 ∨ K4), snapshot form.**  The club `{v, x, y}` receives `v'` (K4
`{v, x, y, v'}`) and becomes `{v, x, v'}`.  `e`, `e'` are adjacent, adjacent to `v` and `v'`, and
are views at a moment `t` (club `{v, x, y}`) and at a later moment `t'` (club `{v, v', x}`).
Then `{e, e', v, x, y, v'}` is a K6. -/
theorem lemma_K (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (e e' v x y v' : V)
    (hee : adj e e') (hev : adj e v) (hev' : adj e v') (he'v : adj e' v) (he'v' : adj e' v')
    (hvx : adj v x) (hvy : adj v y) (hxy : adj x y)
    (hvv' : adj v v') (hxv' : adj x v') (hyv' : adj y v')
    (E2 : View adj C0 C1 C2 e) (hE2 : E2.IsClub v v' x) (hE2deg : E2.Deg0Le4)
    (E1 : View adj C0 C1 C2 e) (hE1 : E1.IsClub v x y) (hE1deg : E1.Deg0Le4)
    (F2 : View adj C0 C1 C2 e') (hF2 : F2.IsClub v v' x) (hF2deg : F2.Deg0Le4)
    (F1 : View adj C0 C1 C2 e') (hF1 : F1.IsClub v x y) (hF1deg : F1.Deg0Le4) :
    IsK6 adj e e' v x y v' := by
  have hex : adj e x := E2.join symm irrefl hno v v' x hE2 hE2deg hev hev'
  have hey : adj e y := E1.join symm irrefl hno v x y hE1 hE1deg hev hex
  have he'x : adj e' x := F2.join symm irrefl hno v v' x hF2 hF2deg he'v he'v'
  have he'y : adj e' y := F1.join symm irrefl hno v x y hF1 hF1deg he'v he'x
  exact ⟨hee, hev, hex, hey, hev', he'v, he'x, he'y, he'v', hvx, hvy, hvv', hxy, hxv', hyv'⟩

/-- **Lemma X and Lemma X2, snapshot form.**  `p`, `q`, `s` are three pairwise adjacent vertices
(members of the K4 of R at m1), each a view at that moment with the K3 whole component
`{o, w, c}` of the other 3-part, and each adjacent to `o` and `w`.  Then `{p, q, s} ∨ {o, w, c}`
is a K6.  (Lemma X: `o` the departed original, `w` the arrival at m2.  Lemma X2: `o`, `w` the two
arrivals.) -/
theorem lemma_X (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj (Sum C0 (Sum C1 C2)))
    (p q s o w c : V)
    (hpq : adj p q) (hps : adj p s) (hqs : adj q s)
    (hpo : adj p o) (hpw : adj p w) (hqo : adj q o) (hqw : adj q w)
    (hso : adj s o) (hsw : adj s w)
    (Vp : View adj C0 C1 C2 p) (hVp : Vp.IsClub o w c) (hVpdeg : Vp.Deg0Le4)
    (Vq : View adj C0 C1 C2 q) (hVq : Vq.IsClub o w c) (hVqdeg : Vq.Deg0Le4)
    (Vs : View adj C0 C1 C2 s) (hVs : Vs.IsClub o w c) (hVsdeg : Vs.Deg0Le4) :
    IsK6 adj p q s o w c := by
  have hpc : adj p c := Vp.join symm irrefl hno o w c hVp hVpdeg hpo hpw
  have hqc : adj q c := Vq.join symm irrefl hno o w c hVq hVqdeg hqo hqw
  have hsc : adj s c := Vs.join symm irrefl hno o w c hVs hVsdeg hso hsw
  obtain ⟨_, _, _, how, hoc, hwc, _⟩ := hVp
  exact ⟨hpq, hps, hpo, hpw, hpc, hqs, hqo, hqw, hqc, hso, hsw, hsc, how, hoc, hwc⟩

/-- **The K6 behind D4, snapshot form.**  `{r1, r2, r3}` is what is left of R after its second
send, complete to the K2 component `{e1, e2}`; `x` arrives and makes the K4 `{r1, r2, r3, x}`.
`W` is the view of `r1` at that moment, with `{r2, r3, x}` a K3 whole component, `{e1, e2}` a
whole component of `P2` and at most three neighbours of `r1` in `P2`.  The counts for `e1` and
`e2` are the hypotheses `hc1`, `hc2` (see `View.six_Sb`).  Then `{e1, e2, r1, r2, r3, x}` is a K6. -/
theorem lemma_D4 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj (Sum C0 (Sum C1 C2))) (k k' : C2) (hk : k ≠ k')
    (j1 j2 j3 : C1) (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3)
    (e1 e2 r1 r2 r3 x t y1 y1' p1 p1' y2 y2' p2 p2' : V)
    (he : adj e1 e2)
    (h11 : adj e1 r1) (h12 : adj e1 r2) (h13 : adj e1 r3)
    (h21 : adj e2 r1) (h22 : adj e2 r2) (h23 : adj e2 r3)
    (hr12 : adj r1 r2) (hr13 : adj r1 r3) (hr1x : adj r1 x)
    (W : View adj C0 C1 C2 r1) (hW : W.IsClub r2 r3 x) (hD : W.IsEdgeComp e1 e2)
    (h10 : ¬ W.P0 e1) (h1' : ¬ W.P1 e1) (h20 : ¬ W.P0 e2) (h2' : ¬ W.P1 e2)
    (hu3 : ∀ z, W.P2 z → adj r1 z → z = e1 ∨ z = e2 ∨ z = t)
    (hc1 : (∀ z, W.P0 z → ¬ (z = r2 ∨ z = r3 ∨ z = x) → adj e1 z → z = y1 ∨ z = y1') ∨
           (∀ z, W.P1 z → adj e1 z → z = p1 ∨ z = p1'))
    (hc2 : (∀ z, W.P0 z → ¬ (z = r2 ∨ z = r3 ∨ z = x) → adj e2 z → z = y2 ∨ z = y2') ∨
           (∀ z, W.P1 z → adj e2 z → z = p2 ∨ z = p2')) :
    IsK6 adj e1 e2 r1 r2 r3 x := by
  have h1x : adj e1 x := W.six_Sb' symm irrefl hno k k' hk j1 j2 j3 hj12 hj13 hj23
    e1 e2 t r2 r3 x y1 y1' p1 p1' hW hD h10 h1' hu3 hc1
  have h2x : adj e2 x := W.six_Sb' symm irrefl hno k k' hk j1 j2 j3 hj12 hj13 hj23
    e2 e1 t r2 r3 x y2 y2' p2 p2' hW hD.symm h20 h2'
    (fun z hz huz => by
      rcases hu3 z hz huz with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)) hc2
  obtain ⟨_, _, _, hr23, hr2x, hr3x, _⟩ := hW
  exact ⟨he, h11, h12, h13, h1x, h21, h22, h23, h2x, hr12, hr13, hr1x, hr23, hr2x, hr3x⟩

end Konigsberg.Areas.Coloring.Mozhan
