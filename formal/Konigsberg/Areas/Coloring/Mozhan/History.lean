/-
A move sequence as a structure, and Lemma S proved from it.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.  Core Lean only; the same
text is `lean/BK/History.lean` in the bkdb repository.

`Hist adj` is a move sequence of length `N` in a graph: at each time `t ≤ N` every vertex has a
part (`loc t`, values 0, 1 for the 3-parts and 2 for the bipartite part) and there is an active
component (`act t`); at each step `t < N` one vertex (`mv t`) of the active component changes part
and nothing else does.  The other fields are the facts that the notes take as inputs:

* `act_part`, `act_closed`, `act_clique`   the active component lies in one part, is a whole
                 component of it, and is a clique when the part is a 3-part (Lemma 4);
* `good`         (V): every vertex of the active component can be left uncoloured;
* `deg4`         (C): an active vertex has at most four neighbours in a 3-part other than its own;
* `deg2`         the profile (3,4,2): when the active K4 sends a vertex into the bipartite part,
                 a member that has never moved has at most two neighbours there (rule S3F and
                 the count 3 + 4 + 2);
* `start`, `once`   the start convention (one vertex of the first active component counts as
                 moved) and "every vertex moves at most once";
* `act_four`, `act_two`, `tri`   in a 3-part the active component is a K4; in the bipartite
                 part an active vertex has exactly two neighbours there, both active (a cycle
                 that is a whole component); a vertex that enters the bipartite part next to two
                 adjacent vertices makes a triangle.

**These fields are assumptions.**  That a counterexample to K6 at Δ = 9 has a move sequence with
these properties is what Lemma 4 under the size-first potential and the rules of the notes say; it
is not formalised.  What this file checks is that Lemma S follows from them: `Hist.lemma_S` has
no view among its hypotheses, only where vertices are and which sets are components at named
times.  The views are obtained from `good`, and the club `{g, r, w}` after the second send is
obtained from the K4 at `m2` by `Hist.club_after`.  `Hist.lemma_S_consec` is the case of mates
that enter one after the other (patterns I and III of the note): there the only hypotheses are
the two K4s, the two moves, that `g` has never moved, and the K2 component that `n` enters.
`Hist.lemma_S'`, `Hist.lemma_X`, `Hist.lemma_K` are Lemma S′, Lemma X = X2 and Lemma K in the
same form, and `Hist.prop_III` is Proposition III of the note with its binding step.
-/

import Konigsberg.Areas.Coloring.Mozhan.Witness

namespace Konigsberg.Areas.Coloring.Mozhan

open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

open Classical

variable {V : Type}

/-- The eight colours 3 + 3 + 2. -/
abbrev Col8 : Type := Sum (Fin 3) (Sum (Fin 3) (Fin 2))

/-- With the parts given by `l`, the vertex `u` can be left uncoloured: each part without `u`
has a proper colouring, with 3, 3 and 2 colours. -/
def Good (adj : V → V → Prop) (l : V → Fin 3) (u : V) : Prop :=
  ∃ (c0 c1 : V → Fin 3) (c2 : V → Fin 2),
    ProperOn adj (fun z => l z = 0 ∧ z ≠ u) c0 ∧
    ProperOn adj (fun z => l z = 1 ∧ z ≠ u) c1 ∧
    ProperOn adj (fun z => l z = 2 ∧ z ≠ u) c2

/-- `{x1, x2, x3}` is a triangle and a whole component of the part `p`. -/
def IsClubAt (adj : V → V → Prop) (l : V → Fin 3) (p : Fin 3) (x1 x2 x3 : V) : Prop :=
  l x1 = p ∧ l x2 = p ∧ l x3 = p ∧ adj x1 x2 ∧ adj x1 x3 ∧ adj x2 x3 ∧
  ∀ z t, l z = p → l t = p → (z = x1 ∨ z = x2 ∨ z = x3) → ¬ (t = x1 ∨ t = x2 ∨ t = x3) → ¬ adj z t

/-- `{d, d'}` is an edge and a whole component of the bipartite part. -/
def IsEdgeAt (adj : V → V → Prop) (l : V → Fin 3) (d d' : V) : Prop :=
  l d = 2 ∧ l d' = 2 ∧ adj d d' ∧
  ∀ z t, l z = 2 → l t = 2 → (z = d ∨ z = d') → ¬ (t = d ∨ t = d') → ¬ adj z t

/-- `u` has at most four neighbours in the part `p`. -/
def DegLe4At (adj : V → V → Prop) (l : V → Fin 3) (p : Fin 3) (u : V) : Prop :=
  ∃ z1 z2 z3 z4 : V, ∀ z, l z = p → adj u z → z = z1 ∨ z = z2 ∨ z = z3 ∨ z = z4

/-- `u` has at most two neighbours in the bipartite part. -/
def DegLe2At (adj : V → V → Prop) (l : V → Fin 3) (u : V) : Prop :=
  ∃ y1 y2 : V, ∀ z, l z = 2 → adj u z → z = y1 ∨ z = y2

variable {adj : V → V → Prop}

/-- The view of `u` that looks at the 3-part `p` (`q` is the other 3-part). -/
def mkView (adj : V → V → Prop) (l : V → Fin 3) (u : V) (p q : Fin 3)
    (hpq : ∀ i : Fin 3, i = p ∨ i = q ∨ i = 2)
    (cp cq : V → Fin 3) (c2 : V → Fin 2)
    (hp : ProperOn adj (fun z => l z = p ∧ z ≠ u) cp)
    (hq : ProperOn adj (fun z => l z = q ∧ z ≠ u) cq)
    (h2 : ProperOn adj (fun z => l z = 2 ∧ z ≠ u) c2) : View adj (Fin 3) (Fin 3) (Fin 2) u where
  P0 := fun z => l z = p ∧ z ≠ u
  P1 := fun z => l z = q ∧ z ≠ u
  P2 := fun z => l z = 2 ∧ z ≠ u
  cover := by
    intro z
    by_cases hz : z = u
    · exact Or.inl hz
    · rcases hpq (l z) with h | h | h
      · exact Or.inr (Or.inl ⟨h, hz⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hz⟩))
  hu0 := fun h => h.2 rfl
  hu2 := fun h => h.2 rfl
  c0 := cp
  c1 := cq
  c2 := c2
  h0 := hp
  h1 := hq
  h2 := h2

theorem Good.exists_view {l : V → Fin 3} {u : V} (hg : Good adj l u) (p : Fin 3)
    (hp : p = 0 ∨ p = 1) :
    ∃ w : View adj (Fin 3) (Fin 3) (Fin 2) u,
      (∀ z, w.P0 z ↔ (l z = p ∧ z ≠ u)) ∧ (∀ z, w.P2 z ↔ (l z = 2 ∧ z ≠ u)) := by
  obtain ⟨c0, c1, c2, h0, h1, h2⟩ := hg
  rcases hp with hp | hp
  · subst hp
    exact ⟨mkView adj l u 0 1 (by decide) c0 c1 c2 h0 h1 h2, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · subst hp
    exact ⟨mkView adj l u 1 0 (by decide) c1 c0 c2 h1 h0 h2, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- **(J)** for parts given by a function: a vertex that can be left uncoloured, is not in the
3-part `p`, has at most four neighbours there and is adjacent to two vertices of a K3 whole
component of `p`, is adjacent to the third. -/
theorem Good.join (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) {l : V → Fin 3} {u : V} (hg : Good adj l u)
    (p : Fin 3) (hp : p = 0 ∨ p = 1) (hup : l u ≠ p) (x1 x2 x3 : V)
    (hclub : IsClubAt adj l p x1 x2 x3) (hdeg : DegLe4At adj l p u)
    (h1 : adj u x1) (h2 : adj u x2) : adj u x3 := by
  obtain ⟨w, hw0, _⟩ := hg.exists_view p hp
  obtain ⟨hx1, hx2, hx3, h12, h13, h23, hcomp⟩ := hclub
  have ne : ∀ x, l x = p → x ≠ u := by
    intro x hx e
    rw [e] at hx
    exact hup hx
  have hW : w.IsClub x1 x2 x3 :=
    ⟨(hw0 x1).2 ⟨hx1, ne x1 hx1⟩, (hw0 x2).2 ⟨hx2, ne x2 hx2⟩, (hw0 x3).2 ⟨hx3, ne x3 hx3⟩,
      h12, h13, h23,
      fun z t hz ht hT hnT => hcomp z t ((hw0 z).1 hz).1 ((hw0 t).1 ht).1 hT hnT⟩
  have hWdeg : w.Deg0Le4 := by
    obtain ⟨z1, z2, z3, z4, hz⟩ := hdeg
    exact ⟨z1, z2, z3, z4, fun z hz0 huz => hz z ((hw0 z).1 hz0).1 huz⟩
  exact w.join symm irrefl hno x1 x2 x3 hW hWdeg h1 h2

/-- **(P)** for parts given by a function. -/
theorem Good.pair (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) {l : V → Fin 3} {u : V} (hg : Good adj l u) (hu : l u ≠ 2)
    (e v y : V) (hD : IsEdgeAt adj l e v)
    (hdeg : ∀ z, l z = 2 → adj u z → z = e ∨ z = y) : adj u v := by
  obtain ⟨w, _, hw2⟩ := hg.exists_view 0 (Or.inl rfl)
  obtain ⟨he, hv, _, hcomp⟩ := hD
  have ne : ∀ x, l x = 2 → x ≠ u := by
    intro x hx e
    rw [e] at hx
    exact hu hx
  have hW : w.IsEdgeComp e v :=
    ⟨(hw2 e).2 ⟨he, ne e he⟩, (hw2 v).2 ⟨hv, ne v hv⟩,
      fun z t hz ht hDz hDt => hcomp z t ((hw2 z).1 hz).1 ((hw2 t).1 ht).1 hDz hDt⟩
  exact w.pair symm irrefl hno (0 : Fin 2) 1 (by decide) e v y hW
    (fun z hz huz => hdeg z ((hw2 z).1 hz).1 huz)

/-- Pairing for a vertex with at most two neighbours in the bipartite part, one of them `d`. -/
theorem Good.pair_of_adj (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) {l : V → Fin 3} {u : V} (hg : Good adj l u) (hu : l u ≠ 2)
    (d d' : V) (hD : IsEdgeAt adj l d d') (hdeg : DegLe2At adj l u) (h : adj u d) : adj u d' := by
  obtain ⟨y1, y2, hy⟩ := hdeg
  rcases hy d hD.1 h with hd | hd
  · exact hg.pair symm irrefl hno hu d d' y2 hD (fun z hz huz => by
      rcases hy z hz huz with h1 | h1
      · exact Or.inl (h1.trans hd.symm)
      · exact Or.inr h1)
  · exact hg.pair symm irrefl hno hu d d' y1 hD (fun z hz huz => by
      rcases hy z hz huz with h1 | h1
      · exact Or.inr h1
      · exact Or.inl (h1.trans hd.symm))

/-- A move sequence of length `N`.  See the head of the file: the fields after `mv_next` are
assumptions (Lemma 4, (V), (C), the profile (3,4,2)). -/
structure Hist (adj : V → V → Prop) where
  N : Nat
  loc : Nat → V → Fin 3
  act : Nat → V → Prop
  mv : Nat → V
  mv_act : ∀ t, t < N → act t (mv t)
  mv_loc : ∀ t, t < N → loc (t + 1) (mv t) ≠ loc t (mv t)
  frame : ∀ t, t < N → ∀ z, z ≠ mv t → loc (t + 1) z = loc t z
  mv_next : ∀ t, t < N → act (t + 1) (mv t)
  act_part : ∀ t, t ≤ N → ∀ x y, act t x → act t y → loc t x = loc t y
  act_closed : ∀ t, t ≤ N → ∀ x z, act t x → loc t z = loc t x → adj x z → act t z
  act_clique : ∀ t, t ≤ N → ∀ x y, act t x → act t y → loc t x ≠ 2 → x ≠ y → adj x y
  good : ∀ t, t ≤ N → ∀ u, act t u → Good adj (loc t) u
  deg4 : ∀ t, t ≤ N → ∀ u, act t u → ∀ p : Fin 3, p ≠ 2 → loc t u ≠ p →
    DegLe4At adj (loc t) p u
  /-- the start convention: one vertex of the first active component counts as moved -/
  start : V
  start_act : act 0 start
  start_fixed : ∀ t, t < N → mv t ≠ start
  /-- every vertex moves at most once -/
  once : ∀ s t, s < N → t < N → mv s = mv t → s = t
  /-- in a 3-part the active component is a K4 -/
  act_four : ∀ t, t ≤ N → ∀ x, act t x → loc t x ≠ 2 →
    ∃ a b c, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ z, act t z ↔ (z = x ∨ z = a ∨ z = b ∨ z = c)
  /-- in the bipartite part the active component is a cycle and a whole component: an active
  vertex has exactly two neighbours in the bipartite part, and both are active -/
  act_two : ∀ t, t ≤ N → ∀ x, act t x → loc t x = 2 →
    ∃ y z, y ≠ z ∧ act t y ∧ act t z ∧ adj x y ∧ adj x z ∧
      ∀ w, loc t w = 2 → adj x w → w = y ∨ w = z
  /-- a vertex that enters the bipartite part next to two adjacent vertices makes a triangle -/
  tri : ∀ t, t < N → loc (t + 1) (mv t) = 2 → ∀ d d', loc t d = 2 → loc t d' = 2 →
    adj (mv t) d → adj (mv t) d' → adj d d' → ∀ z, act (t + 1) z → z = mv t ∨ z = d ∨ z = d'
  deg2 : ∀ t, t < N → loc t (mv t) ≠ 2 → loc (t + 1) (mv t) = 2 →
    ∀ g, act t g → g ≠ start → (∀ s, s < t → mv s ≠ g) → DegLe2At adj (loc t) g

/-- **(D), departure.**  If the active component at time `t` is the K4 `{x, a, b, c}` of the
3-part `p` and `x` moves, then at time `t + 1` the set `{a, b, c}` is a K3 whole component of
`p`. -/
theorem Hist.club_after (H : Hist adj) (t : Nat) (ht : t < H.N) (p : Fin 3) (hp2 : p ≠ 2)
    (x a b c : V) (hx : H.mv t = x)
    (hK : ∀ z, H.act t z ↔ (z = x ∨ z = a ∨ z = b ∨ z = c)) (hpx : H.loc t x = p)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsClubAt adj (H.loc (t + 1)) p a b c := by
  have htN : t ≤ H.N := Nat.le_of_lt ht
  have ax : H.act t x := (hK x).2 (Or.inl rfl)
  have aa : H.act t a := (hK a).2 (Or.inr (Or.inl rfl))
  have ab : H.act t b := (hK b).2 (Or.inr (Or.inr (Or.inl rfl)))
  have ac : H.act t c := (hK c).2 (Or.inr (Or.inr (Or.inr rfl)))
  have la : H.loc t a = p := (H.act_part t htN a x aa ax).trans hpx
  have lb : H.loc t b = p := (H.act_part t htN b x ab ax).trans hpx
  have lc : H.loc t c = p := (H.act_part t htN c x ac ax).trans hpx
  have fr : ∀ z, z ≠ x → H.loc (t + 1) z = H.loc t z := by
    intro z hz
    apply H.frame t ht z
    rw [hx]
    exact hz
  have la' : H.loc (t + 1) a = p := (fr a (fun h => hxa h.symm)).trans la
  have lb' : H.loc (t + 1) b = p := (fr b (fun h => hxb h.symm)).trans lb
  have lc' : H.loc (t + 1) c = p := (fr c (fun h => hxc h.symm)).trans lc
  have n2a : H.loc t a ≠ 2 := by rw [la]; exact hp2
  have n2b : H.loc t b ≠ 2 := by rw [lb]; exact hp2
  have hxout : H.loc (t + 1) x ≠ p := by
    have h := H.mv_loc t ht
    rw [hx, hpx] at h
    exact h
  refine ⟨la', lb', lc', H.act_clique t htN a b aa ab n2a hab, H.act_clique t htN a c aa ac n2a hac,
    H.act_clique t htN b c ab ac n2b hbc, ?_⟩
  intro z s hz hs hT hnT hadj
  have hsx : s ≠ x := by
    intro h
    rw [h] at hs
    exact hxout hs
  have ls : H.loc t s = p := (fr s hsx).symm.trans hs
  have az : H.act t z := by
    rcases hT with h | h | h
    · rw [h]; exact aa
    · rw [h]; exact ab
    · rw [h]; exact ac
  have lz : H.loc t z = p := (H.act_part t htN z x az ax).trans hpx
  have as : H.act t s := H.act_closed t htN z s az (ls.trans lz.symm) hadj
  rcases (hK s).1 as with h | h | h | h
  · exact hsx h
  · exact hnT (Or.inl h)
  · exact hnT (Or.inr (Or.inl h))
  · exact hnT (Or.inr (Or.inr h))

/-- **Entry.**  If `n` moves into the bipartite part and is adjacent to `e` and `v`, which are
there, then at time `t + 1` both are in the active component (and still in the bipartite part). -/
theorem Hist.enter (H : Hist adj) (irrefl : ∀ x, ¬ adj x x) (t : Nat) (ht : t < H.N)
    (n e : V) (hn : H.mv t = n) (hto : H.loc (t + 1) n = 2) (he : H.loc t e = 2)
    (hne : adj n e) : H.act (t + 1) e ∧ H.loc (t + 1) e = 2 := by
  have hen : e ≠ n := by
    intro h
    rw [h] at hne
    exact irrefl n hne
  have le' : H.loc (t + 1) e = 2 := by
    have h := H.frame t ht e (by rw [hn]; exact hen)
    exact h.trans he
  have an : H.act (t + 1) n := by
    have h := H.mv_next t ht
    rw [hn] at h
    exact h
  exact ⟨H.act_closed (t + 1) (Nat.succ_le_of_lt ht) n e an (le'.trans hto.symm) hne, le'⟩

/-- **Lemma S (the witness lemma) from a move sequence.**  R is a club of the 3-part `p`.
At time `m1` its K4 contains `e, n, g, r`.  At time `m2 > m1` its K4 is `{n, g, r, w}`, and `n`
moves into the bipartite part, entering the K2 component `{e, v}`; `g` has never moved.  At some
time `T` the vertex `v` is in the active component, in the bipartite part, while `{n, g, r}` is a
K3 whole component of `p`.  Then `{e, v, n, g, r, w}` is a K6. -/
theorem Hist.lemma_S (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (p : Fin 3) (hp : p = 0 ∨ p = 1)
    (m1 m2 T : Nat) (h12 : m1 < m2) (hm2 : m2 < H.N) (hT : T ≤ H.N)
    (e v n g r w : V)
    (a1e : H.act m1 e) (a1n : H.act m1 n) (a1g : H.act m1 g) (a1r : H.act m1 r)
    (hpe : H.loc m1 e = p)
    (den : e ≠ n) (deg : e ≠ g) (der : e ≠ r) (dng : n ≠ g) (dnr : n ≠ r) (dgr : g ≠ r)
    (hK2 : ∀ z, H.act m2 z ↔ (z = n ∨ z = g ∨ z = r ∨ z = w))
    (hpn : H.loc m2 n = p) (dnw : n ≠ w) (dgw : g ≠ w) (drw : r ≠ w)
    (hmv : H.mv m2 = n) (hto : H.loc (m2 + 1) n = 2)
    (hgs : g ≠ H.start) (hg : ∀ s, s < m2 → H.mv s ≠ g)
    (hD : IsEdgeAt adj (H.loc m2) e v) (hnv : adj n v)
    (aTv : H.act T v) (hTv : H.loc T v = 2) (hTclub : IsClubAt adj (H.loc T) p n g r) :
    IsK6 adj e v n g r w := by
  have hp2 : p ≠ 2 := by
    rcases hp with h | h <;> rw [h] <;> decide
  have hm1 : m1 ≤ H.N := Nat.le_of_lt (Nat.lt_trans h12 hm2)
  have hm2' : m2 ≤ H.N := Nat.le_of_lt hm2
  have hm3 : m2 + 1 ≤ H.N := Nat.succ_le_of_lt hm2
  -- the K4 at m1
  have l1 : ∀ x, H.act m1 x → H.loc m1 x ≠ 2 := by
    intro x hx
    rw [(H.act_part m1 hm1 x e hx a1e).trans hpe]
    exact hp2
  have hen : adj e n := H.act_clique m1 hm1 e n a1e a1n (l1 e a1e) den
  have heg : adj e g := H.act_clique m1 hm1 e g a1e a1g (l1 e a1e) deg
  have her : adj e r := H.act_clique m1 hm1 e r a1e a1r (l1 e a1e) der
  have hng : adj n g := H.act_clique m1 hm1 n g a1n a1g (l1 n a1n) dng
  have hnr : adj n r := H.act_clique m1 hm1 n r a1n a1r (l1 n a1n) dnr
  have hgr : adj g r := H.act_clique m1 hm1 g r a1g a1r (l1 g a1g) dgr
  -- the K4 at m2
  have a2n : H.act m2 n := (hK2 n).2 (Or.inl rfl)
  have a2g : H.act m2 g := (hK2 g).2 (Or.inr (Or.inl rfl))
  have a2r : H.act m2 r := (hK2 r).2 (Or.inr (Or.inr (Or.inl rfl)))
  have a2w : H.act m2 w := (hK2 w).2 (Or.inr (Or.inr (Or.inr rfl)))
  have l2 : ∀ x, H.act m2 x → H.loc m2 x ≠ 2 := by
    intro x hx
    rw [(H.act_part m2 hm2' x n hx a2n).trans hpn]
    exact hp2
  have hnw : adj n w := H.act_clique m2 hm2' n w a2n a2w (l2 n a2n) dnw
  have hgw : adj g w := H.act_clique m2 hm2' g w a2g a2w (l2 g a2g) dgw
  have hrw : adj r w := H.act_clique m2 hm2' r w a2r a2w (l2 r a2r) drw
  have hev : adj e v := hD.2.2.1
  -- (1) Pairing at m2: g ~ v
  have hmvloc : H.loc m2 (H.mv m2) ≠ 2 := by rw [hmv]; exact l2 n a2n
  have hmvto : H.loc (m2 + 1) (H.mv m2) = 2 := by rw [hmv]; exact hto
  have hgdeg : DegLe2At adj (H.loc m2) g := H.deg2 m2 hm2 hmvloc hmvto g a2g hgs hg
  have hgv : adj g v := (H.good m2 hm2' g a2g).pair_of_adj symm irrefl hno (l2 g a2g) e v hD hgdeg
    (symm e g heg)
  have hvg : adj v g := symm g v hgv
  have hvn : adj v n := symm n v hnv
  -- (2) the view of v at T: v ~ r
  have hvp : H.loc T v ≠ p := by
    rw [hTv]
    exact fun h => hp2 h.symm
  have hvr : adj v r := (H.good T hT v aTv).join symm irrefl hno p hp hvp n g r hTclub
    (H.deg4 T hT v aTv p hp2 hvp) hvn hvg
  -- (3) after n has entered: the club {g, r, w} and the views of v and e
  have hclub3 : IsClubAt adj (H.loc (m2 + 1)) p g r w :=
    H.club_after m2 hm2 p hp2 n g r w hmv hK2 hpn dng dnr dnw dgr dgw drw
  have hne : adj n e := symm e n hen
  obtain ⟨a3e, l3e⟩ := H.enter irrefl m2 hm2 n e hmv hto hD.1 hne
  obtain ⟨a3v, l3v⟩ := H.enter irrefl m2 hm2 n v hmv hto hD.2.1 hnv
  have hvp3 : H.loc (m2 + 1) v ≠ p := by
    rw [l3v]
    exact fun h => hp2 h.symm
  have hep3 : H.loc (m2 + 1) e ≠ p := by
    rw [l3e]
    exact fun h => hp2 h.symm
  have hvw : adj v w := (H.good (m2 + 1) hm3 v a3v).join symm irrefl hno p hp hvp3 g r w hclub3
    (H.deg4 (m2 + 1) hm3 v a3v p hp2 hvp3) hvg hvr
  have hew : adj e w := (H.good (m2 + 1) hm3 e a3e).join symm irrefl hno p hp hep3 g r w hclub3
    (H.deg4 (m2 + 1) hm3 e a3e p hp2 hep3) heg her
  exact ⟨hev, hen, heg, her, hew, hvn, hvg, hvr, hvw, hng, hnr, hnw, hgr, hgw, hrw⟩

theorem IsEdgeAt.symm (symm : ∀ x y, adj x y → adj y x) {l : V → Fin 3} {d d' : V}
    (h : IsEdgeAt adj l d d') : IsEdgeAt adj l d' d := by
  obtain ⟨hd, hd', hdd, hcomp⟩ := h
  exact ⟨hd', hd, symm d d' hdd,
    fun z t hz ht hDz hDt => hcomp z t hz ht hDz.symm (fun h => hDt h.symm)⟩

/-- **Lemma S′ from a move sequence.**  The K4 of the club R (3-part `p`) at time `m1` is
`{e, u1, u2, r}`; `e` moves into the bipartite part, entering the K2 component `{d, d'}`; `u1` and
`u2` have never moved and each has a neighbour in `{d, d'}`.  Then `{d, d'} ∨ {e, u1, u2, r}` is
a K6. -/
theorem Hist.lemma_S' (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (p : Fin 3) (hp : p = 0 ∨ p = 1) (m1 : Nat) (hm1 : m1 < H.N)
    (d d' e u1 u2 r : V)
    (hK : ∀ z, H.act m1 z ↔ (z = e ∨ z = u1 ∨ z = u2 ∨ z = r)) (hpe : H.loc m1 e = p)
    (deu1 : e ≠ u1) (deu2 : e ≠ u2) (der : e ≠ r) (du12 : u1 ≠ u2) (du1r : u1 ≠ r) (du2r : u2 ≠ r)
    (hmv : H.mv m1 = e) (hto : H.loc (m1 + 1) e = 2)
    (hs1 : u1 ≠ H.start) (hs2 : u2 ≠ H.start)
    (hu1 : ∀ s, s < m1 → H.mv s ≠ u1) (hu2 : ∀ s, s < m1 → H.mv s ≠ u2)
    (hD : IsEdgeAt adj (H.loc m1) d d') (hed : adj e d) (hed' : adj e d')
    (h1 : adj u1 d ∨ adj u1 d') (h2 : adj u2 d ∨ adj u2 d') :
    IsK6 adj d d' e u1 u2 r := by
  have hp2 : p ≠ 2 := by
    rcases hp with h | h <;> rw [h] <;> decide
  have hm : m1 ≤ H.N := Nat.le_of_lt hm1
  have hm' : m1 + 1 ≤ H.N := Nat.succ_le_of_lt hm1
  have ae : H.act m1 e := (hK e).2 (Or.inl rfl)
  have au1 : H.act m1 u1 := (hK u1).2 (Or.inr (Or.inl rfl))
  have au2 : H.act m1 u2 := (hK u2).2 (Or.inr (Or.inr (Or.inl rfl)))
  have ar : H.act m1 r := (hK r).2 (Or.inr (Or.inr (Or.inr rfl)))
  have l1 : ∀ x, H.act m1 x → H.loc m1 x ≠ 2 := by
    intro x hx
    rw [(H.act_part m1 hm x e hx ae).trans hpe]
    exact hp2
  have heu1 : adj e u1 := H.act_clique m1 hm e u1 ae au1 (l1 e ae) deu1
  have heu2 : adj e u2 := H.act_clique m1 hm e u2 ae au2 (l1 e ae) deu2
  have her : adj e r := H.act_clique m1 hm e r ae ar (l1 e ae) der
  have hu12 : adj u1 u2 := H.act_clique m1 hm u1 u2 au1 au2 (l1 u1 au1) du12
  have hu1r : adj u1 r := H.act_clique m1 hm u1 r au1 ar (l1 u1 au1) du1r
  have hu2r : adj u2 r := H.act_clique m1 hm u2 r au2 ar (l1 u2 au2) du2r
  have hmvloc : H.loc m1 (H.mv m1) ≠ 2 := by rw [hmv]; exact l1 e ae
  have hmvto : H.loc (m1 + 1) (H.mv m1) = 2 := by rw [hmv]; exact hto
  have dg1 : DegLe2At adj (H.loc m1) u1 := H.deg2 m1 hm1 hmvloc hmvto u1 au1 hs1 hu1
  have dg2 : DegLe2At adj (H.loc m1) u2 := H.deg2 m1 hm1 hmvloc hmvto u2 au2 hs2 hu2
  have g1 := H.good m1 hm u1 au1
  have g2 := H.good m1 hm u2 au2
  have b1 : adj u1 d ∧ adj u1 d' := by
    rcases h1 with h | h
    · exact ⟨h, g1.pair_of_adj symm irrefl hno (l1 u1 au1) d d' hD dg1 h⟩
    · exact ⟨g1.pair_of_adj symm irrefl hno (l1 u1 au1) d' d (hD.symm symm) dg1 h, h⟩
  have b2 : adj u2 d ∧ adj u2 d' := by
    rcases h2 with h | h
    · exact ⟨h, g2.pair_of_adj symm irrefl hno (l1 u2 au2) d d' hD dg2 h⟩
    · exact ⟨g2.pair_of_adj symm irrefl hno (l1 u2 au2) d' d (hD.symm symm) dg2 h, h⟩
  have hdu1 : adj d u1 := symm u1 d b1.1
  have hdu2 : adj d u2 := symm u2 d b2.1
  have hd'u1 : adj d' u1 := symm u1 d' b1.2
  have hd'u2 : adj d' u2 := symm u2 d' b2.2
  have hclub : IsClubAt adj (H.loc (m1 + 1)) p u1 u2 r :=
    H.club_after m1 hm1 p hp2 e u1 u2 r hmv hK hpe deu1 deu2 der du12 du1r du2r
  obtain ⟨ad, ld⟩ := H.enter irrefl m1 hm1 e d hmv hto hD.1 hed
  obtain ⟨ad', ld'⟩ := H.enter irrefl m1 hm1 e d' hmv hto hD.2.1 hed'
  have hdp : H.loc (m1 + 1) d ≠ p := by
    rw [ld]
    exact fun h => hp2 h.symm
  have hd'p : H.loc (m1 + 1) d' ≠ p := by
    rw [ld']
    exact fun h => hp2 h.symm
  have hdr : adj d r := (H.good (m1 + 1) hm' d ad).join symm irrefl hno p hp hdp u1 u2 r hclub
    (H.deg4 (m1 + 1) hm' d ad p hp2 hdp) hdu1 hdu2
  have hd'r : adj d' r := (H.good (m1 + 1) hm' d' ad').join symm irrefl hno p hp hd'p u1 u2 r hclub
    (H.deg4 (m1 + 1) hm' d' ad' p hp2 hd'p) hd'u1 hd'u2
  exact ⟨hD.2.2.1, symm e d hed, hdu1, hdu2, hdr, symm e d' hed', hd'u1, hd'u2, hd'r,
    heu1, heu2, her, hu12, hu1r, hu2r⟩

/-- **Lemma X and Lemma X2 from a move sequence.**  At time `t` the vertices `x1, x2, x3` are in
the active component, which lies in a 3-part other than `q`; `{o, w, c}` is a K3 whole component
of the 3-part `q`; each `xi` is adjacent to `o` and `w`.  Then `{x1, x2, x3} ∨ {o, w, c}` is a K6. -/
theorem Hist.lemma_X (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (q : Fin 3) (hq : q = 0 ∨ q = 1) (t : Nat) (ht : t ≤ H.N)
    (x1 x2 x3 o w c : V)
    (a1 : H.act t x1) (a2 : H.act t x2) (a3 : H.act t x3)
    (hl : H.loc t x1 ≠ q) (hl2 : H.loc t x1 ≠ 2)
    (d12 : x1 ≠ x2) (d13 : x1 ≠ x3) (d23 : x2 ≠ x3)
    (hclub : IsClubAt adj (H.loc t) q o w c)
    (h1o : adj x1 o) (h1w : adj x1 w) (h2o : adj x2 o) (h2w : adj x2 w)
    (h3o : adj x3 o) (h3w : adj x3 w) :
    IsK6 adj x1 x2 x3 o w c := by
  have hq2 : q ≠ 2 := by
    rcases hq with h | h <;> rw [h] <;> decide
  have e2 : H.loc t x2 = H.loc t x1 := H.act_part t ht x2 x1 a2 a1
  have e3 : H.loc t x3 = H.loc t x1 := H.act_part t ht x3 x1 a3 a1
  have hl' : H.loc t x2 ≠ q := by rw [e2]; exact hl
  have hl'' : H.loc t x3 ≠ q := by rw [e3]; exact hl
  have hl2' : H.loc t x2 ≠ 2 := by rw [e2]; exact hl2
  have h12 : adj x1 x2 := H.act_clique t ht x1 x2 a1 a2 hl2 d12
  have h13 : adj x1 x3 := H.act_clique t ht x1 x3 a1 a3 hl2 d13
  have h23 : adj x2 x3 := H.act_clique t ht x2 x3 a2 a3 hl2' d23
  have h1c : adj x1 c := (H.good t ht x1 a1).join symm irrefl hno q hq hl o w c hclub
    (H.deg4 t ht x1 a1 q hq2 hl) h1o h1w
  have h2c : adj x2 c := (H.good t ht x2 a2).join symm irrefl hno q hq hl' o w c hclub
    (H.deg4 t ht x2 a2 q hq2 hl') h2o h2w
  have h3c : adj x3 c := (H.good t ht x3 a3).join symm irrefl hno q hq hl'' o w c hclub
    (H.deg4 t ht x3 a3 q hq2 hl'') h3o h3w
  obtain ⟨_, _, _, how, hoc, hwc, _⟩ := hclub
  exact ⟨h12, h13, h1o, h1w, h1c, h23, h2o, h2w, h2c, h3o, h3w, h3c, how, hoc, hwc⟩

/-- **Lemma K from a move sequence.**  `e`, `e'` are adjacent, adjacent to `v` and `v'`, and are in
the active component, in the bipartite part, at the times `t` and `t'`.  At `t` the set `{v, x, y}`
is a K3 whole component of the 3-part `q`; at `t'` it is `{v, v', x}`; and `y ~ v'` (the K4 when `v'`
arrived).  Then `{e, e', v, x, y, v'}` is a K6. -/
theorem Hist.lemma_K (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (q : Fin 3) (hq : q = 0 ∨ q = 1)
    (t t' : Nat) (ht : t ≤ H.N) (ht' : t' ≤ H.N) (e e' v x y v' : V)
    (ae : H.act t e) (ae' : H.act t e') (le : H.loc t e = 2)
    (be : H.act t' e) (be' : H.act t' e') (le' : H.loc t' e = 2)
    (hee : adj e e') (hev : adj e v) (hev' : adj e v') (he'v : adj e' v) (he'v' : adj e' v')
    (hc1 : IsClubAt adj (H.loc t) q v x y) (hc2 : IsClubAt adj (H.loc t') q v v' x)
    (hyv' : adj y v') :
    IsK6 adj e e' v x y v' := by
  have hq2 : q ≠ 2 := by
    rcases hq with h | h <;> rw [h] <;> decide
  have n1 : H.loc t e ≠ q := by rw [le]; exact fun h => hq2 h.symm
  have n1' : H.loc t e' ≠ q := by
    rw [H.act_part t ht e' e ae' ae, le]
    exact fun h => hq2 h.symm
  have n2 : H.loc t' e ≠ q := by rw [le']; exact fun h => hq2 h.symm
  have n2' : H.loc t' e' ≠ q := by
    rw [H.act_part t' ht' e' e be' be, le']
    exact fun h => hq2 h.symm
  have hex : adj e x := (H.good t' ht' e be).join symm irrefl hno q hq n2 v v' x hc2
    (H.deg4 t' ht' e be q hq2 n2) hev hev'
  have hey : adj e y := (H.good t ht e ae).join symm irrefl hno q hq n1 v x y hc1
    (H.deg4 t ht e ae q hq2 n1) hev hex
  have he'x : adj e' x := (H.good t' ht' e' be').join symm irrefl hno q hq n2' v v' x hc2
    (H.deg4 t' ht' e' be' q hq2 n2') he'v he'v'
  have he'y : adj e' y := (H.good t ht e' ae').join symm irrefl hno q hq n1' v x y hc1
    (H.deg4 t ht e' ae' q hq2 n1') he'v he'x
  obtain ⟨_, _, _, hvx, hvy, hxy, _⟩ := hc1
  obtain ⟨_, _, _, hvv', _, hv'x, _⟩ := hc2
  exact ⟨hee, hev, hex, hey, hev', he'v, he'x, he'y, he'v', hvx, hvy, hvv', hxy,
    symm v' x hv'x, hyv'⟩

/-- **Lemma S for consecutive mates (patterns I and III), from a move sequence.**  The K4 of
the club R (3-part `p`) at time `m1` is `{e, n, g, r}`; `e` moves into the bipartite part next
to `v`, which is there.  At time `m2 > m1` the K4 of R is `{n, g, r, w}`, `g` has never moved, and
`n` moves into the bipartite part, entering the K2 component `{e, v}`.  Then
`{e, v, n, g, r, w}` is a K6.  (The moment `T` of `Hist.lemma_S` is `m1 + 1`.) -/
theorem Hist.lemma_S_consec (H : Hist adj) (symm : ∀ x y, adj x y → adj y x)
    (irrefl : ∀ x, ¬ adj x x) (hno : NoCol adj Col8) (p : Fin 3) (hp : p = 0 ∨ p = 1)
    (m1 m2 : Nat) (h12 : m1 < m2) (hm2 : m2 < H.N)
    (e v n g r w : V)
    (hK1 : ∀ z, H.act m1 z ↔ (z = e ∨ z = n ∨ z = g ∨ z = r)) (hpe : H.loc m1 e = p)
    (den : e ≠ n) (deg : e ≠ g) (der : e ≠ r) (dng : n ≠ g) (dnr : n ≠ r) (dgr : g ≠ r)
    (hmv1 : H.mv m1 = e) (hto1 : H.loc (m1 + 1) e = 2) (hv1 : H.loc m1 v = 2) (hev : adj e v)
    (hK2 : ∀ z, H.act m2 z ↔ (z = n ∨ z = g ∨ z = r ∨ z = w))
    (hpn : H.loc m2 n = p) (dnw : n ≠ w) (dgw : g ≠ w) (drw : r ≠ w)
    (hmv : H.mv m2 = n) (hto : H.loc (m2 + 1) n = 2)
    (hgs : g ≠ H.start) (hg : ∀ s, s < m2 → H.mv s ≠ g)
    (hD : IsEdgeAt adj (H.loc m2) e v) (hnv : adj n v) :
    IsK6 adj e v n g r w := by
  have hp2 : p ≠ 2 := by
    rcases hp with h | h <;> rw [h] <;> decide
  have hm1 : m1 < H.N := Nat.lt_trans h12 hm2
  have hclub : IsClubAt adj (H.loc (m1 + 1)) p n g r :=
    H.club_after m1 hm1 p hp2 e n g r hmv1 hK1 hpe den deg der dng dnr dgr
  obtain ⟨av, lv⟩ := H.enter irrefl m1 hm1 e v hmv1 hto1 hv1 hev
  exact H.lemma_S symm irrefl hno p hp m1 m2 (m1 + 1) h12 hm2 (Nat.succ_le_of_lt hm1) e v n g r w
    ((hK1 e).2 (Or.inl rfl)) ((hK1 n).2 (Or.inr (Or.inl rfl)))
    ((hK1 g).2 (Or.inr (Or.inr (Or.inl rfl)))) ((hK1 r).2 (Or.inr (Or.inr (Or.inr rfl))))
    hpe den deg der dng dnr dgr hK2 hpn dnw dgw drw hmv hto hgs hg hD hnv av lv hclub

/-- **Proposition III from a move sequence** (pattern III of the note, the club R idle between
the first entry and its first send).  At time `t1` the vertices `e1`, `b` are in the active
component, in the bipartite part, and `{e2, e3, c}` is a K3 whole component of the 3-part `q`.
At time `m1` the K4 of R is `{e2, e3, c, h}` and `e2` moves into the bipartite part, entering the
K2 component `{e1, b}`; `e3` has never moved and is adjacent to `e1` (it enters `{e1, e2}` later).
Then `{e1, b, e2, e3, c, h}` is a K6. -/
theorem Hist.prop_III (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (q : Fin 3) (hq : q = 0 ∨ q = 1)
    (t1 m1 : Nat) (ht1 : t1 ≤ H.N) (hm1 : m1 < H.N) (e1 b e2 e3 c h : V)
    (a1e : H.act t1 e1) (a1b : H.act t1 b) (l1e : H.loc t1 e1 = 2)
    (hc1 : IsClubAt adj (H.loc t1) q e2 e3 c)
    (hK : ∀ z, H.act m1 z ↔ (z = e2 ∨ z = e3 ∨ z = c ∨ z = h)) (hpe : H.loc m1 e2 = q)
    (d23 : e2 ≠ e3) (d2c : e2 ≠ c) (d2h : e2 ≠ h) (d3c : e3 ≠ c) (d3h : e3 ≠ h) (dch : c ≠ h)
    (hmv : H.mv m1 = e2) (hto : H.loc (m1 + 1) e2 = 2)
    (hD : IsEdgeAt adj (H.loc m1) e1 b) (h21 : adj e2 e1) (h2b : adj e2 b)
    (hs3 : e3 ≠ H.start) (hu3 : ∀ s, s < m1 → H.mv s ≠ e3) (h31 : adj e3 e1) :
    IsK6 adj e1 b e2 e3 c h := by
  have hq2 : q ≠ 2 := by
    rcases hq with h | h <;> rw [h] <;> decide
  have hm : m1 ≤ H.N := Nat.le_of_lt hm1
  have hm' : m1 + 1 ≤ H.N := Nat.succ_le_of_lt hm1
  have a2 : H.act m1 e2 := (hK e2).2 (Or.inl rfl)
  have a3 : H.act m1 e3 := (hK e3).2 (Or.inr (Or.inl rfl))
  have ac : H.act m1 c := (hK c).2 (Or.inr (Or.inr (Or.inl rfl)))
  have ah : H.act m1 h := (hK h).2 (Or.inr (Or.inr (Or.inr rfl)))
  have lm : ∀ x, H.act m1 x → H.loc m1 x ≠ 2 := by
    intro x hx
    rw [(H.act_part m1 hm x e2 hx a2).trans hpe]
    exact hq2
  have h23 : adj e2 e3 := H.act_clique m1 hm e2 e3 a2 a3 (lm e2 a2) d23
  have h2c : adj e2 c := H.act_clique m1 hm e2 c a2 ac (lm e2 a2) d2c
  have h2h : adj e2 h := H.act_clique m1 hm e2 h a2 ah (lm e2 a2) d2h
  have h3c : adj e3 c := H.act_clique m1 hm e3 c a3 ac (lm e3 a3) d3c
  have h3h : adj e3 h := H.act_clique m1 hm e3 h a3 ah (lm e3 a3) d3h
  have hch : adj c h := H.act_clique m1 hm c h ac ah (lm c ac) dch
  -- binding: e3 ~ b, by Pairing at m1
  have hmvloc : H.loc m1 (H.mv m1) ≠ 2 := by rw [hmv]; exact lm e2 a2
  have hmvto : H.loc (m1 + 1) (H.mv m1) = 2 := by rw [hmv]; exact hto
  have h3b : adj e3 b := (H.good m1 hm e3 a3).pair_of_adj symm irrefl hno (lm e3 a3) e1 b hD
    (H.deg2 m1 hm1 hmvloc hmvto e3 a3 hs3 hu3) h31
  have h12 : adj e1 e2 := symm e2 e1 h21
  have h13 : adj e1 e3 := symm e3 e1 h31
  have hb2 : adj b e2 := symm e2 b h2b
  have hb3 : adj b e3 := symm e3 b h3b
  -- the views of e1 and b at t1
  have n1 : H.loc t1 e1 ≠ q := by rw [l1e]; exact fun h => hq2 h.symm
  have n1b : H.loc t1 b ≠ q := by
    rw [H.act_part t1 ht1 b e1 a1b a1e, l1e]
    exact fun h => hq2 h.symm
  have h1c : adj e1 c := (H.good t1 ht1 e1 a1e).join symm irrefl hno q hq n1 e2 e3 c hc1
    (H.deg4 t1 ht1 e1 a1e q hq2 n1) h12 h13
  have hbc : adj b c := (H.good t1 ht1 b a1b).join symm irrefl hno q hq n1b e2 e3 c hc1
    (H.deg4 t1 ht1 b a1b q hq2 n1b) hb2 hb3
  -- the views of e1 and b after e2 has entered
  have hc2 : IsClubAt adj (H.loc (m1 + 1)) q e3 c h :=
    H.club_after m1 hm1 q hq2 e2 e3 c h hmv hK hpe d23 d2c d2h d3c d3h dch
  obtain ⟨b1, k1⟩ := H.enter irrefl m1 hm1 e2 e1 hmv hto hD.1 h21
  obtain ⟨bb, kb⟩ := H.enter irrefl m1 hm1 e2 b hmv hto hD.2.1 h2b
  have n2 : H.loc (m1 + 1) e1 ≠ q := by rw [k1]; exact fun h => hq2 h.symm
  have n2b : H.loc (m1 + 1) b ≠ q := by rw [kb]; exact fun h => hq2 h.symm
  have h1h : adj e1 h := (H.good (m1 + 1) hm' e1 b1).join symm irrefl hno q hq n2 e3 c h hc2
    (H.deg4 (m1 + 1) hm' e1 b1 q hq2 n2) h13 h1c
  have hbh : adj b h := (H.good (m1 + 1) hm' b bb).join symm irrefl hno q hq n2b e3 c h hc2
    (H.deg4 (m1 + 1) hm' b bb q hq2 n2b) hb3 hbc
  exact ⟨hD.2.2.1, h12, h13, h1c, h1h, hb2, hb3, hbc, hbh, h23, h2c, h2h, h3c, h3h, hch⟩

end Konigsberg.Areas.Coloring.Mozhan
