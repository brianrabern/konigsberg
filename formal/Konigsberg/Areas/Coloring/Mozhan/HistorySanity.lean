/-
Sanity check for `History.lean`: a move sequence exists, and it satisfies the hypotheses of
`Hist.lemma_S`.

MACHINE-WRITTEN, KERNEL-CHECKED.  The same text is `lean/BK/HistorySanity.lean` in the bkdb
repository.  The graph is K9 on `Fin 9`.  Three moves:

  time 0   parts {0,1,2,3} | {6,7,8} | {4,5}      active {0,1,2,3}   0 moves to the bipartite part
  time 1   parts {1,2,3}   | {6,7,8} | {0,4,5}    active {0,4,5}     4 moves to the first 3-part
  time 2   parts {1,2,3,4} | {6,7,8} | {0,5}      active {1,2,3,4}   1 moves to the bipartite part
  time 3   parts {2,3,4}   | {6,7,8} | {0,1,5}    active {0,1,5}

With e = 0, n = 1, g = 2, r = 3, w = 4, v = 5, m1 = 0, m2 = 2, T = 1 this is the situation of
Lemma S.  So the fields of `Hist` are consistent with each other and with the hypotheses of
`Hist.lemma_S`.  It says nothing about graphs without a K6.
-/

import Konigsberg.Areas.Coloring.Mozhan.Sender
import Konigsberg.Areas.Coloring.Mozhan.WitnessSanity

namespace Konigsberg.Areas.Coloring.Mozhan

open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

abbrev loc9_0 : Fin 9 → Fin 3 := fun z => if z.val ≤ 3 then 0 else if z.val ≤ 5 then 2 else 1
abbrev loc9_1 : Fin 9 → Fin 3 := fun z => if z = 0 then 2 else loc9_0 z
abbrev loc9_2 : Fin 9 → Fin 3 := fun z => if z = 4 then 0 else loc9_1 z
abbrev loc9_3 : Fin 9 → Fin 3 := fun z => if z = 1 then 2 else loc9_2 z

abbrev act9_0 : Fin 9 → Prop := fun z => z.val ≤ 3
abbrev act9_1 : Fin 9 → Prop := fun z => z = 0 ∨ z = 4 ∨ z = 5
abbrev act9_2 : Fin 9 → Prop := fun z => z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4
abbrev act9_3 : Fin 9 → Prop := fun z => z = 0 ∨ z = 1 ∨ z = 5

/-- The rank of `z` in its part, `u` left out: a proper colouring of each part of K9 without
`u`, as long as the part without `u` is small enough. -/
def rank9 (l : Fin 9 → Fin 3) (u z : Fin 9) : Nat :=
  (if (0 : Fin 9) < z ∧ l 0 = l z ∧ (0 : Fin 9) ≠ u then 1 else 0) +
  (if (1 : Fin 9) < z ∧ l 1 = l z ∧ (1 : Fin 9) ≠ u then 1 else 0) +
  (if (2 : Fin 9) < z ∧ l 2 = l z ∧ (2 : Fin 9) ≠ u then 1 else 0) +
  (if (3 : Fin 9) < z ∧ l 3 = l z ∧ (3 : Fin 9) ≠ u then 1 else 0) +
  (if (4 : Fin 9) < z ∧ l 4 = l z ∧ (4 : Fin 9) ≠ u then 1 else 0) +
  (if (5 : Fin 9) < z ∧ l 5 = l z ∧ (5 : Fin 9) ≠ u then 1 else 0) +
  (if (6 : Fin 9) < z ∧ l 6 = l z ∧ (6 : Fin 9) ≠ u then 1 else 0) +
  (if (7 : Fin 9) < z ∧ l 7 = l z ∧ (7 : Fin 9) ≠ u then 1 else 0)

def col9_3 (l : Fin 9 → Fin 3) (u z : Fin 9) : Fin 3 := ⟨rank9 l u z % 3, Nat.mod_lt _ (by decide)⟩
def col9_2 (l : Fin 9 → Fin 3) (u z : Fin 9) : Fin 2 := ⟨rank9 l u z % 2, Nat.mod_lt _ (by decide)⟩

/-- `Good` in K9 when the rank colouring is proper on each part without `u`. -/
theorem good9_of (l : Fin 9 → Fin 3) (u : Fin 9)
    (h : ∀ x y : Fin 9, x ≠ u → y ≠ u → x ≠ y → l x = l y →
      (l x ≠ 2 → col9_3 l u x ≠ col9_3 l u y) ∧ (l x = 2 → col9_2 l u x ≠ col9_2 l u y)) :
    Good adj9 l u := by
  refine ⟨col9_3 l u, col9_3 l u, col9_2 l u, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    exact (h x y hx.2 hy.2 hxy (hx.1.trans hy.1.symm)).1 (by rw [hx.1]; decide)
  · intro x y hx hy hxy
    exact (h x y hx.2 hy.2 hxy (hx.1.trans hy.1.symm)).1 (by rw [hx.1]; decide)
  · intro x y hx hy hxy
    exact (h x y hx.2 hy.2 hxy (hx.1.trans hy.1.symm)).2 hx.1

theorem good9_0 : ∀ u : Fin 9, act9_0 u → Good adj9 loc9_0 u := by
  intro u hu
  apply good9_of
  revert u
  decide

theorem good9_1 : ∀ u : Fin 9, act9_1 u → Good adj9 loc9_1 u := by
  intro u hu
  apply good9_of
  revert u
  decide

theorem good9_2 : ∀ u : Fin 9, act9_2 u → Good adj9 loc9_2 u := by
  intro u hu
  apply good9_of
  revert u
  decide

theorem good9_3 : ∀ u : Fin 9, act9_3 u → Good adj9 loc9_3 u := by
  intro u hu
  apply good9_of
  revert u
  decide

/-- The move sequence of the head of the file. -/
@[reducible] def hist9 : Hist adj9 where
  N := 3
  loc := fun t z => if t = 0 then loc9_0 z else if t = 1 then loc9_1 z else if t = 2 then loc9_2 z else loc9_3 z
  act := fun t z => if t = 0 then act9_0 z else if t = 1 then act9_1 z else if t = 2 then act9_2 z else act9_3 z
  mv := fun t => if t = 0 then 0 else if t = 1 then 4 else 1
  mv_act := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | (k + 3), h => exact absurd h (by omega)
  mv_loc := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | (k + 3), h => exact absurd h (by omega)
  frame := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | (k + 3), h => exact absurd h (by omega)
  mv_next := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | (k + 3), h => exact absurd h (by omega)
  act_part := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | (k + 4), h => exact absurd h (by omega)
  act_closed := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | (k + 4), h => exact absurd h (by omega)
  act_clique := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | (k + 4), h => exact absurd h (by omega)
  good := by
    intro t ht
    match t, ht with
    | 0, _ => exact good9_0
    | 1, _ => exact good9_1
    | 2, _ => exact good9_2
    | 3, _ => exact good9_3
    | (k + 4), h => exact absurd h (by omega)
  deg4 := by
    intro t ht u _ p hp2 _
    have h1 : ∀ z : Fin 9, (loc9_0 z = 1 → z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 8) ∧
        (loc9_1 z = 1 → z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 8) ∧ (loc9_2 z = 1 → z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 8) ∧
        (loc9_3 z = 1 → z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 8) := by decide
    have h0 : ∀ z : Fin 9, (loc9_0 z = 0 → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) ∧
        (loc9_1 z = 0 → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 3) ∧ (loc9_2 z = 0 → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4) ∧
        (loc9_3 z = 0 → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 4) := by decide
    match p, hp2 with
    | 0, _ =>
      match t, ht with
      | 0, _ => exact ⟨0, 1, 2, 3, fun z hz _ => (h0 z).1 hz⟩
      | 1, _ => exact ⟨1, 2, 3, 3, fun z hz _ => (h0 z).2.1 hz⟩
      | 2, _ => exact ⟨1, 2, 3, 4, fun z hz _ => (h0 z).2.2.1 hz⟩
      | 3, _ => exact ⟨2, 3, 4, 4, fun z hz _ => (h0 z).2.2.2 hz⟩
      | (k + 4), h => exact absurd h (by omega)
    | 1, _ =>
      match t, ht with
      | 0, _ => exact ⟨6, 7, 8, 8, fun z hz _ => (h1 z).1 hz⟩
      | 1, _ => exact ⟨6, 7, 8, 8, fun z hz _ => (h1 z).2.1 hz⟩
      | 2, _ => exact ⟨6, 7, 8, 8, fun z hz _ => (h1 z).2.2.1 hz⟩
      | 3, _ => exact ⟨6, 7, 8, 8, fun z hz _ => (h1 z).2.2.2 hz⟩
      | (k + 4), h => exact absurd h (by omega)
    | 2, h => exact absurd rfl h
  start := 3
  start_act := by decide
  start_fixed := by
    intro t ht
    match t, ht with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | (k + 3), h => exact absurd h (by omega)
  once := by
    intro s t hs ht
    match s, hs, t, ht with
    | 0, _, 0, _ => intro _; rfl
    | 0, _, 1, _ => decide
    | 0, _, 2, _ => decide
    | 1, _, 0, _ => decide
    | 1, _, 1, _ => intro _; rfl
    | 1, _, 2, _ => decide
    | 2, _, 0, _ => decide
    | 2, _, 1, _ => decide
    | 2, _, 2, _ => intro _; rfl
    | (k + 3), h, _, _ => exact absurd h (by omega)
    | _, _, (k + 3), h => exact absurd h (by omega)
  act_four := by
    intro t ht
    have h0 : ∀ x : Fin 9, act9_0 x → x ≠ (x + 1) % 4 ∧ x ≠ (x + 2) % 4 ∧ x ≠ (x + 3) % 4 ∧
        (x + 1) % 4 ≠ (x + 2) % 4 ∧ (x + 1) % 4 ≠ (x + 3) % 4 ∧ (x + 2) % 4 ≠ (x + 3) % 4 ∧
        ∀ z, act9_0 z ↔ (z = x ∨ z = (x + 1) % 4 ∨ z = (x + 2) % 4 ∨ z = (x + 3) % 4) := by decide
    have h2 : ∀ x : Fin 9, act9_2 x → x ≠ x % 4 + 1 ∧ x ≠ (x + 1) % 4 + 1 ∧ x ≠ (x + 2) % 4 + 1 ∧
        x % 4 + 1 ≠ (x + 1) % 4 + 1 ∧ x % 4 + 1 ≠ (x + 2) % 4 + 1 ∧
        (x + 1) % 4 + 1 ≠ (x + 2) % 4 + 1 ∧
        ∀ z, act9_2 z ↔ (z = x ∨ z = x % 4 + 1 ∨ z = (x + 1) % 4 + 1 ∨ z = (x + 2) % 4 + 1) := by
      decide
    match t, ht with
    | 0, _ =>
      intro x hx _
      exact ⟨_, _, _, h0 x hx⟩
    | 1, _ =>
      intro x hx hl
      exact absurd (by revert x; decide) hl
    | 2, _ =>
      intro x hx _
      exact ⟨_, _, _, h2 x hx⟩
    | 3, _ =>
      intro x hx hl
      exact absurd (by revert x; decide) hl
    | (k + 4), h => exact absurd h (by omega)
  act_two := by
    intro t ht
    have h1 : ∀ x : Fin 9, act9_1 x → loc9_1 x = 2 →
        (if x = 0 then (4 : Fin 9) else if x = 4 then 5 else 0) ≠
          (if x = 0 then (5 : Fin 9) else if x = 4 then 0 else 4) ∧
        act9_1 (if x = 0 then 4 else if x = 4 then 5 else 0) ∧
        act9_1 (if x = 0 then 5 else if x = 4 then 0 else 4) ∧
        adj9 x (if x = 0 then 4 else if x = 4 then 5 else 0) ∧
        adj9 x (if x = 0 then 5 else if x = 4 then 0 else 4) ∧
        ∀ w, loc9_1 w = 2 → adj9 x w →
          w = (if x = 0 then 4 else if x = 4 then 5 else 0) ∨
          w = (if x = 0 then 5 else if x = 4 then 0 else 4) := by decide
    have h3 : ∀ x : Fin 9, act9_3 x → loc9_3 x = 2 →
        (if x = 0 then (1 : Fin 9) else if x = 1 then 5 else 0) ≠
          (if x = 0 then (5 : Fin 9) else if x = 1 then 0 else 1) ∧
        act9_3 (if x = 0 then 1 else if x = 1 then 5 else 0) ∧
        act9_3 (if x = 0 then 5 else if x = 1 then 0 else 1) ∧
        adj9 x (if x = 0 then 1 else if x = 1 then 5 else 0) ∧
        adj9 x (if x = 0 then 5 else if x = 1 then 0 else 1) ∧
        ∀ w, loc9_3 w = 2 → adj9 x w →
          w = (if x = 0 then 1 else if x = 1 then 5 else 0) ∨
          w = (if x = 0 then 5 else if x = 1 then 0 else 1) := by decide
    have n0 : ∀ x : Fin 9, act9_0 x → loc9_0 x ≠ 2 := by decide
    have n2 : ∀ x : Fin 9, act9_2 x → loc9_2 x ≠ 2 := by decide
    match t, ht with
    | 0, _ =>
      intro x hx hl
      exact absurd hl (n0 x hx)
    | 1, _ =>
      intro x hx hl
      exact ⟨_, _, h1 x hx hl⟩
    | 2, _ =>
      intro x hx hl
      exact absurd hl (n2 x hx)
    | 3, _ =>
      intro x hx hl
      exact ⟨_, _, h3 x hx hl⟩
    | (k + 4), h => exact absurd h (by omega)
  tri := by
    intro t ht
    have h0 : ∀ d d' : Fin 9, loc9_0 d = 2 → loc9_0 d' = 2 → d ≠ d' →
        ∀ z, act9_1 z → z = 0 ∨ z = d ∨ z = d' := by decide
    have h2 : ∀ d d' : Fin 9, loc9_2 d = 2 → loc9_2 d' = 2 → d ≠ d' →
        ∀ z, act9_3 z → z = 1 ∨ z = d ∨ z = d' := by decide
    match t, ht with
    | 0, _ =>
      intro _ d d' hd hd' _ _ hdd
      exact h0 d d' hd hd' hdd
    | 1, _ =>
      intro h
      exact absurd h (by decide)
    | 2, _ =>
      intro _ d d' hd hd' _ _ hdd
      exact h2 d d' hd hd' hdd
    | (k + 3), h => exact absurd h (by omega)
  deg2 := by
    intro t ht
    have h2 : ∀ z : Fin 9, (loc9_0 z = 2 → z = 4 ∨ z = 5) ∧ (loc9_2 z = 2 → z = 0 ∨ z = 5) := by decide
    match t, ht with
    | 0, _ =>
      intro _ _ g _ _ _
      exact ⟨4, 5, fun z hz _ => (h2 z).1 hz⟩
    | 1, _ =>
      intro h
      exact absurd (by decide) h
    | 2, _ =>
      intro _ _ g _ _ _
      exact ⟨0, 5, fun z hz _ => (h2 z).2 hz⟩
    | (k + 3), h => exact absurd h (by omega)

/-- The hypotheses of `Hist.lemma_S` hold for `hist9`. -/
example : IsK6 adj9 0 5 1 2 3 4 :=
  hist9.lemma_S adj9_symm adj9_irrefl noCol9 0 (Or.inl rfl) 0 2 1 (by decide) (by decide) (by decide)
    0 5 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by
      intro s hs
      match s, hs with
      | 0, _ => decide
      | 1, _ => decide
      | (k + 2), h => exact absurd h (by omega))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide)
    (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The hypotheses of `Hist.lemma_S_consec` hold for `hist9`. -/
example : IsK6 adj9 0 5 1 2 3 4 :=
  hist9.lemma_S_consec adj9_symm adj9_irrefl noCol9 0 (Or.inl rfl) 0 2 (by decide) (by decide)
    0 5 1 2 3 4
    (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by
      intro s hs
      match s, hs with
      | 0, _ => decide
      | 1, _ => decide
      | (k + 2), h => exact absurd h (by omega))
    ⟨by decide, by decide, by decide, by decide⟩ (by decide)

/-- The hypotheses of `Hist.witness_K6` hold for `hist9`: Lemma S with nothing assumed about the
structure of the two K4s. -/
example : ∃ r w, IsK6 adj9 0 5 1 2 r w :=
  hist9.witness_K6 adj9_symm adj9_irrefl noCol9 0 (Or.inl rfl) 0 2 (by decide) (by decide)
    0 5 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    ⟨by decide, by decide, by decide, by decide⟩ (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by
      intro s hs
      match s, hs with
      | 0, _ => decide
      | 1, _ => decide
      | (k + 2), h => exact absurd h (by omega))

/-- The hypotheses of `Hist.sender_idle_or_once` hold for `hist9` (with e = 0, n = 1). -/
example : True := by
  have _h := hist9.sender_idle_or_once adj9_symm 0 (by decide) 0 2 (by decide) (by decide) 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  trivial

end Konigsberg.Areas.Coloring.Mozhan
