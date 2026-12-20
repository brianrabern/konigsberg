/-
The witness case of the sender, from the fields of `Hist` alone.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.  Core Lean only; the same
text is `lean/BK/Sender.lean` in the bkdb repository.

`Hist.witness_structure`: if a club of the 3-part `p` sends `e` at time `m1` and `n` at time
`m2 > m1` into the bipartite part, `n` and `e` are adjacent, and the K4 at `m2` has a member
`g ≠ n` that has never moved (and is not the start vertex), then the K4 at `m1` is `{e, n, g, r}`,
the club is not active in between (`{n, g, r}` is a K3 whole component at every time strictly
between), and the K4 at `m2` is `{n, g, r, w}` with the same `r`.
The proof follows the club `{n, g, r}` from `m1 + 1` to `m2` with `Hist.club_step`: an arrival in
between would make a K4 with no vertex that is allowed to move.

`Hist.witness_K6`: **Lemma S for consecutive mates with no structural hypothesis.**  Two sends
from one 3-part into the bipartite part, the first next to `v`, the second into the K2 component
`{e, v}`, and an unmoved member of the second K4: then there is a K6.

`Hist.witness_K6'`: the same for any pattern.  The other vertex `v` of the K2 component only has
to be in the active component, in the bipartite part, at some time strictly between the two
sends (for mates that are the first and the third entrant, `v` is the second entrant and that
time is just after its entry).  So **the witness case of the K2 lemma is complete in `Hist`.**

`Hist.sender_idle_or_once`: with no hypothesis about a witness, the sender is either idle between
its two sends (Lemma S, or the case X1 of the note) or active exactly once (the case X2); in each
case the two K4s and the clubs in between are named.
-/

import Konigsberg.Areas.Coloring.Mozhan.Dynamics

namespace Konigsberg.Areas.Coloring.Mozhan

open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

open Classical

variable {V : Type} {adj : V → V → Prop}

/-- Rename three of the four members of a set of four. -/
theorem four_reorder {A : V → Prop} {e a b c n g : V}
    (hK : ∀ z, A z ↔ (z = e ∨ z = a ∨ z = b ∨ z = c))
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (An : A n) (Ag : A g) (hen : e ≠ n) (heg : e ≠ g) (hng : n ≠ g) :
    ∃ r, e ≠ r ∧ n ≠ r ∧ g ≠ r ∧ ∀ z, A z ↔ (z = e ∨ z = n ∨ z = g ∨ z = r) := by
  have hn : n = a ∨ n = b ∨ n = c := ((hK n).1 An).resolve_left (fun h => hen h.symm)
  have hg : g = a ∨ g = b ∨ g = c := ((hK g).1 Ag).resolve_left (fun h => heg h.symm)
  rcases hn with hn | hn | hn <;> rcases hg with hg | hg | hg
  · exact absurd (hn.trans hg.symm) hng
  · subst hn; subst hg
    exact ⟨c, hec, hac, hbc, hK⟩
  · subst hn; subst hg
    refine ⟨b, heb, hab, fun h => hbc h.symm, fun z => (hK z).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · subst hn; subst hg
    refine ⟨c, hec, hbc, hac, fun z => (hK z).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · exact absurd (hn.trans hg.symm) hng
  · subst hn; subst hg
    refine ⟨a, hea, fun h => hab h.symm, fun h => hac h.symm, fun z => (hK z).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · subst hn; subst hg
    refine ⟨b, heb, fun h => hbc h.symm, hab, fun z => (hK z).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · subst hn; subst hg
    refine ⟨a, hea, fun h => hac h.symm, fun h => hab h.symm, fun z => (hK z).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · exact absurd (hn.trans hg.symm) hng

/-- **The witness case: structure of the sender.**  See the head of the file. -/
theorem Hist.witness_structure (H : Hist adj) (symm : ∀ x y, adj x y → adj y x)
    (p : Fin 3) (hp2 : p ≠ 2) (m1 m2 : Nat) (h12 : m1 < m2) (hm2 : m2 < H.N) (e n g : V)
    (hmv1 : H.mv m1 = e) (hpe : H.loc m1 e = p) (hto1 : H.loc (m1 + 1) e = 2)
    (hmv : H.mv m2 = n) (hpn : H.loc m2 n = p) (hen : adj e n)
    (a2g : H.act m2 g) (dng : n ≠ g) (hgs : g ≠ H.start) (hg : ∀ s, s < m2 → H.mv s ≠ g) :
    ∃ r w, e ≠ n ∧ e ≠ g ∧ e ≠ r ∧ n ≠ r ∧ g ≠ r ∧ n ≠ w ∧ g ≠ w ∧ r ≠ w ∧
      (∀ z, H.act m1 z ↔ (z = e ∨ z = n ∨ z = g ∨ z = r)) ∧
      (∀ z, H.act m2 z ↔ (z = n ∨ z = g ∨ z = r ∨ z = w)) ∧
      (∀ t, m1 < t → t < m2 → IsClubAt adj (H.loc t) p n g r) := by
  have hm1 : m1 < H.N := Nat.lt_trans h12 hm2
  have hm1' : m1 ≤ H.N := Nat.le_of_lt hm1
  have hm2' : m2 ≤ H.N := Nat.le_of_lt hm2
  have un : ∀ s, s < m2 → H.mv s ≠ n := H.unmoved_before hm2 hmv
  have den : e ≠ n := by
    intro h
    exact un m1 h12 (hmv1.trans h)
  have deg : e ≠ g := by
    intro h
    exact hg m1 h12 (hmv1.trans h)
  -- n and g are in the K4 at m1
  have a2n : H.act m2 n := by
    have h := H.mv_act m2 hm2
    rw [hmv] at h
    exact h
  have ln1 : H.loc m1 n = p := by
    have h := H.loc_const n m1 m2 (Nat.le_of_lt h12) hm2' (fun r _ hr => un r hr)
    exact h.symm.trans hpn
  have lg2 : H.loc m2 g = p := (H.act_part m2 hm2' g n a2g a2n).trans hpn
  have lg1 : H.loc m1 g = p := by
    have h := H.loc_const g m1 m2 (Nat.le_of_lt h12) hm2' (fun r _ hr => hg r hr)
    exact h.symm.trans lg2
  have hng : adj n g := H.act_clique m2 hm2' n g a2n a2g (by rw [hpn]; exact hp2) dng
  have a1e : H.act m1 e := by
    have h := H.mv_act m1 hm1
    rw [hmv1] at h
    exact h
  have a1n : H.act m1 n := H.act_closed m1 hm1' e n a1e (ln1.trans hpe.symm) hen
  have a1g : H.act m1 g := H.act_closed m1 hm1' n g a1n (lg1.trans ln1.symm) hng
  obtain ⟨a, b, c, hea, heb, hec, hab, hac, hbc, hK⟩ :=
    H.act_four m1 hm1' e a1e (by rw [hpe]; exact hp2)
  obtain ⟨r, der, dnr, dgr, hK1⟩ := four_reorder hK hea heb hec hab hac hbc a1n a1g den deg dng
  have a1r : H.act m1 r := (hK1 r).2 (Or.inr (Or.inr (Or.inr rfl)))
  -- r is the arrival at m1 (or the start vertex): it does not move from m1 on
  have hr : ∀ t, m1 ≤ t → t < H.N → H.mv t ≠ r := by
    cases m1 with
    | zero =>
      have hs : H.start = r := by
        rcases (hK1 H.start).1 H.start_act with h | h | h | h
        · exact absurd (hmv1.trans h.symm) (H.start_fixed 0 hm1)
        · exact absurd (hmv.trans h.symm) (H.start_fixed m2 hm2)
        · exact absurd h.symm hgs
        · exact h
      intro t _ ht h
      exact H.start_fixed t ht (h.trans hs.symm)
    | succ k =>
      have hk : k < H.N := Nat.lt_of_succ_lt hm1
      have ak : H.act (k + 1) (H.mv k) := H.mv_next k hk
      have hkr : H.mv k = r := by
        rcases (hK1 (H.mv k)).1 ak with h | h | h | h
        · have := H.once k (k + 1) hk hm1 (h.trans hmv1.symm)
          omega
        · have := H.once k m2 hk hm2 (h.trans hmv.symm)
          omega
        · exact absurd h (hg k (by omega))
        · exact h
      intro t ht htN h
      have := H.once t k htN hk (h.trans hkr.symm)
      omega
  -- m2 is not m1 + 1
  have h13 : m1 + 1 < m2 := by
    apply Classical.byContradiction
    intro hlt
    have hm : m2 = m1 + 1 := by omega
    have ae : H.act (m1 + 1) e := by
      have h := H.mv_next m1 hm1
      rw [hmv1] at h
      exact h
    rw [hm] at a2n hpn
    have h := H.act_part (m1 + 1) (Nat.succ_le_of_lt hm1) n e a2n ae
    rw [hpn, hto1] at h
    exact hp2 h
  -- the club {n, g, r} from m1 + 1 until just before m2
  have hQ : ∀ k, m1 + 1 + k < m2 → IsClubAt adj (H.loc (m1 + 1 + k)) p n g r := by
    intro k
    induction k with
    | zero =>
      intro _
      exact H.club_after m1 hm1 p hp2 e n g r hmv1 hK1 hpe den deg der dng dnr dgr
    | succ j ih =>
      intro hj
      have hj' : m1 + 1 + j < m2 := by omega
      have htN : m1 + 1 + j < H.N := Nat.lt_trans hj' hm2
      rcases H.club_step symm (m1 + 1 + j) htN p hp2 n g r (ih hj') with h | ⟨_, hKt⟩
      · exact h
      · exfalso
        have ht1 : m1 + 1 + j + 1 < H.N := Nat.lt_trans hj hm2
        rcases (hKt _).1 (H.mv_act (m1 + 1 + j + 1) ht1) with h | h | h | h
        · have := H.once _ _ ht1 htN h
          omega
        · have := H.once _ _ ht1 hm2 (h.trans hmv.symm)
          omega
        · exact hg (m1 + 1 + j + 1) hj h
        · exact hr (m1 + 1 + j + 1) (by omega) ht1 h
  have hclubs : ∀ t, m1 < t → t < m2 → IsClubAt adj (H.loc t) p n g r := by
    intro t h1 h2
    obtain ⟨k, hk⟩ : ∃ k, t = m1 + 1 + k := ⟨t - (m1 + 1), by omega⟩
    subst hk
    exact hQ k h2
  -- the last step: the arrival w
  obtain ⟨k0, hk0⟩ : ∃ k0, m2 = m1 + 1 + k0 + 1 := ⟨m2 - (m1 + 2), by omega⟩
  subst hk0
  have htN : m1 + 1 + k0 < H.N := Nat.lt_of_succ_lt hm2
  rcases H.club_step symm (m1 + 1 + k0) htN p hp2 n g r (hQ k0 (by omega)) with h | ⟨_, hKt⟩
  · exact absurd a2n (H.club_not_act _ hm2' p hp2 n g r h n (Or.inl rfl))
  · refine ⟨r, H.mv (m1 + 1 + k0), den, deg, der, dnr, dgr, ?_, ?_, ?_, hK1, ?_, hclubs⟩
    · intro h
      have := H.once _ _ hm2 htN (hmv.trans h)
      omega
    · exact fun h => hg (m1 + 1 + k0) (by omega) h.symm
    · exact fun h => hr (m1 + 1 + k0) (by omega) htN h.symm
    · intro z
      refine (hKt z).trans ⟨?_, ?_⟩ <;> (intro h; rcases h with h | h | h | h <;> simp [h])

/-- **Lemma S for consecutive mates, from the fields of `Hist` alone.**  A club of the 3-part `p`
sends `e` at time `m1` into the bipartite part, next to `v`.  At time `m2 > m1` it sends `n`
into the bipartite part, where `{e, v}` is a K2 whole component and `n` is adjacent to both.  If
the K4 at `m2` has a member `g ≠ n` that has never moved and is not the start vertex, the graph
has a K6. -/
theorem Hist.witness_K6 (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hno : NoCol adj Col8) (p : Fin 3) (hp : p = 0 ∨ p = 1)
    (m1 m2 : Nat) (h12 : m1 < m2) (hm2 : m2 < H.N) (e v n g : V)
    (hmv1 : H.mv m1 = e) (hpe : H.loc m1 e = p) (hto1 : H.loc (m1 + 1) e = 2)
    (hv1 : H.loc m1 v = 2) (hev : adj e v)
    (hmv : H.mv m2 = n) (hpn : H.loc m2 n = p) (hto : H.loc (m2 + 1) n = 2)
    (hD : IsEdgeAt adj (H.loc m2) e v) (hne : adj n e) (hnv : adj n v)
    (a2g : H.act m2 g) (dng : n ≠ g) (hgs : g ≠ H.start) (hg : ∀ s, s < m2 → H.mv s ≠ g) :
    ∃ r w, IsK6 adj e v n g r w := by
  have hp2 : p ≠ 2 := by
    rcases hp with h | h <;> rw [h] <;> decide
  obtain ⟨r, w, den, deg, der, dnr, dgr, dnw, dgw, drw, hK1, hK2, _⟩ :=
    H.witness_structure symm p hp2 m1 m2 h12 hm2 e n g hmv1 hpe hto1 hmv hpn (symm n e hne)
      a2g dng hgs hg
  exact ⟨r, w, H.lemma_S_consec symm irrefl hno p hp m1 m2 h12 hm2 e v n g r w hK1 hpe
    den deg der dng dnr dgr hmv1 hto1 hv1 hev hK2 hpn dnw dgw drw hmv hto hgs hg hD hnv⟩

/-- **Lemma S for any pattern, from the fields of `Hist` alone.**  A club of the 3-part `p` sends
`e` at time `m1` and `n` at time `m2 > m1` into the bipartite part; `n` enters the K2 whole
component `{e, v}`; at some time `T` strictly between, `v` is in the active component, in the
bipartite part.  If the K4 at `m2` has a member `g ≠ n` that has never moved and is not the start
vertex, the graph has a K6. -/
theorem Hist.witness_K6' (H : Hist adj) (symm : ∀ x y, adj x y → adj y x)
    (irrefl : ∀ x, ¬ adj x x) (hno : NoCol adj Col8) (p : Fin 3) (hp : p = 0 ∨ p = 1)
    (m1 m2 T : Nat) (h1T : m1 < T) (hT2 : T < m2) (hm2 : m2 < H.N) (e v n g : V)
    (hmv1 : H.mv m1 = e) (hpe : H.loc m1 e = p) (hto1 : H.loc (m1 + 1) e = 2)
    (aTv : H.act T v) (hTv : H.loc T v = 2)
    (hmv : H.mv m2 = n) (hpn : H.loc m2 n = p) (hto : H.loc (m2 + 1) n = 2)
    (hD : IsEdgeAt adj (H.loc m2) e v) (hne : adj n e) (hnv : adj n v)
    (a2g : H.act m2 g) (dng : n ≠ g) (hgs : g ≠ H.start) (hg : ∀ s, s < m2 → H.mv s ≠ g) :
    ∃ r w, IsK6 adj e v n g r w := by
  have hp2 : p ≠ 2 := by
    rcases hp with h | h <;> rw [h] <;> decide
  have h12 : m1 < m2 := Nat.lt_trans h1T hT2
  obtain ⟨r, w, den, deg, der, dnr, dgr, dnw, dgw, drw, hK1, hK2, hclubs⟩ :=
    H.witness_structure symm p hp2 m1 m2 h12 hm2 e n g hmv1 hpe hto1 hmv hpn (symm n e hne)
      a2g dng hgs hg
  exact ⟨r, w, H.lemma_S symm irrefl hno p hp m1 m2 T h12 hm2 (Nat.le_of_lt (Nat.lt_trans hT2 hm2))
    e v n g r w
    ((hK1 e).2 (Or.inl rfl)) ((hK1 n).2 (Or.inr (Or.inl rfl)))
    ((hK1 g).2 (Or.inr (Or.inr (Or.inl rfl)))) ((hK1 r).2 (Or.inr (Or.inr (Or.inr rfl))))
    hpe den deg der dng dnr dgr hK2 hpn dnw dgw drw hmv hto hgs hg hD hnv aTv hTv
    (hclubs T h1T hT2)⟩

/-- Name the other two of the four members when one is known. -/
theorem three_pick {A : V → Prop} {e a b c n : V}
    (hK : ∀ z, A z ↔ (z = e ∨ z = a ∨ z = b ∨ z = c))
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (An : A n) (hen : e ≠ n) :
    ∃ y z, e ≠ y ∧ e ≠ z ∧ n ≠ y ∧ n ≠ z ∧ y ≠ z ∧ ∀ v, A v ↔ (v = e ∨ v = n ∨ v = y ∨ v = z) := by
  have hn : n = a ∨ n = b ∨ n = c := ((hK n).1 An).resolve_left (fun h => hen h.symm)
  rcases hn with hn | hn | hn
  · subst hn
    exact ⟨b, c, heb, hec, hab, hac, hbc, hK⟩
  · subst hn
    refine ⟨a, c, hea, hec, fun h => hab h.symm, hbc, hac, fun v => (hK v).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])
  · subst hn
    refine ⟨a, b, hea, heb, fun h => hac h.symm, fun h => hbc h.symm, hab,
      fun v => (hK v).trans ⟨?_, ?_⟩⟩ <;>
      (intro h; rcases h with h | h | h | h <;> simp [h])

/-- **The sender between its two sends: idle, or active exactly once.**  A club of the 3-part `p`
sends `e` at time `m1` and `n` at time `m2 > m1` into the bipartite part, and `e ~ n`.  Then the K4
at `m1` is `{e, n, r, g}`, where `r` does not move from `m1` on (it is the arrival at `m1` or the
start vertex), and one of the following holds.

* **Idle.**  `{n, r, g}` is a K3 whole component at every time strictly between, and the K4 at `m2`
  is `{n, r, g, w}`, `w` the vertex that moved just before.  (Lemma S when `g` has never moved;
  the case X1 of the note otherwise.)
* **Active once** (the case X2).  At a time `A` strictly between, `w1` arrives and makes the K4
  `{w1, n, r, g}`; `g` leaves at once; `{w1, n, r}` is then a K3 whole component until `w2`
  arrives, and the K4 at `m2` is `{n, r, w1, w2}`. -/
theorem Hist.sender_idle_or_once (H : Hist adj) (symm : ∀ x y, adj x y → adj y x)
    (p : Fin 3) (hp2 : p ≠ 2) (m1 m2 : Nat) (h12 : m1 < m2) (hm2 : m2 < H.N) (e n : V)
    (hmv1 : H.mv m1 = e) (hpe : H.loc m1 e = p) (hto1 : H.loc (m1 + 1) e = 2)
    (hmv : H.mv m2 = n) (hpn : H.loc m2 n = p) (hen : adj e n) :
    ∃ r g, e ≠ n ∧ e ≠ r ∧ e ≠ g ∧ n ≠ r ∧ n ≠ g ∧ r ≠ g ∧
      (∀ z, H.act m1 z ↔ (z = e ∨ z = n ∨ z = r ∨ z = g)) ∧
      (∀ t, m1 ≤ t → t < H.N → H.mv t ≠ r) ∧
      ((∃ w k, m2 = k + 1 ∧ H.mv k = w ∧ n ≠ w ∧ r ≠ w ∧ g ≠ w ∧
          (∀ t, m1 < t → t < m2 → H.mv t ≠ g) ∧
          (∀ z, H.act m2 z ↔ (z = n ∨ z = r ∨ z = g ∨ z = w)) ∧
          (∀ t, m1 < t → t < m2 → IsClubAt adj (H.loc t) p n r g)) ∨
       (∃ w1 w2 A k, m1 < A ∧ A + 1 < m2 ∧ m2 = k + 1 ∧ H.mv A = w1 ∧ H.mv (A + 1) = g ∧
          H.mv k = w2 ∧ w1 ≠ n ∧ w1 ≠ r ∧ w1 ≠ g ∧ w2 ≠ n ∧ w2 ≠ r ∧ w2 ≠ w1 ∧
          (∀ z, H.act (A + 1) z ↔ (z = w1 ∨ z = n ∨ z = r ∨ z = g)) ∧
          (∀ z, H.act m2 z ↔ (z = n ∨ z = r ∨ z = w1 ∨ z = w2)) ∧
          (∀ t, m1 < t → t ≤ A → IsClubAt adj (H.loc t) p n r g) ∧
          (∀ t, A + 1 < t → t < m2 → IsClubAt adj (H.loc t) p w1 n r))) := by
  have hm1 : m1 < H.N := Nat.lt_trans h12 hm2
  have hm1' : m1 ≤ H.N := Nat.le_of_lt hm1
  have hm2' : m2 ≤ H.N := Nat.le_of_lt hm2
  have un : ∀ s, s < m2 → H.mv s ≠ n := H.unmoved_before hm2 hmv
  have den : e ≠ n := fun h => un m1 h12 (hmv1.trans h)
  have a2n : H.act m2 n := by
    have h := H.mv_act m2 hm2
    rw [hmv] at h
    exact h
  have ln1 : H.loc m1 n = p := by
    have h := H.loc_const n m1 m2 (Nat.le_of_lt h12) hm2' (fun r _ hr => un r hr)
    exact h.symm.trans hpn
  have a1e : H.act m1 e := by
    have h := H.mv_act m1 hm1
    rw [hmv1] at h
    exact h
  have a1n : H.act m1 n := H.act_closed m1 hm1' e n a1e (ln1.trans hpe.symm) hen
  obtain ⟨a, b, c, hea, heb, hec, hab, hac, hbc, hK⟩ :=
    H.act_four m1 hm1' e a1e (by rw [hpe]; exact hp2)
  obtain ⟨y, z, hey, hez, hny, hnz, hyz, hKyz⟩ := three_pick hK hea heb hec hab hac hbc a1n den
  -- the arrival at m1 is y or z
  obtain ⟨ar, aar, har⟩ := H.arrival m1 hm1'
  have har' : ar = y ∨ ar = z := by
    rcases (hKyz ar).1 aar with h | h | h | h
    · exact absurd (hmv1.trans h.symm) (har m1 (Nat.le_refl _) hm1)
    · exact absurd (hmv.trans h.symm) (har m2 (Nat.le_of_lt h12) hm2)
    · exact Or.inl h
    · exact Or.inr h
  have hrg : ∃ r g, e ≠ r ∧ e ≠ g ∧ n ≠ r ∧ n ≠ g ∧ r ≠ g ∧
      (∀ v, H.act m1 v ↔ (v = e ∨ v = n ∨ v = r ∨ v = g)) ∧
      (∀ t, m1 ≤ t → t < H.N → H.mv t ≠ r) := by
    rcases har' with h | h
    · rw [h] at har
      exact ⟨y, z, hey, hez, hny, hnz, hyz, hKyz, har⟩
    · rw [h] at har
      refine ⟨z, y, hez, hey, hnz, hny, fun e => hyz e.symm, fun v => (hKyz v).trans ⟨?_, ?_⟩, har⟩ <;>
        (intro h; rcases h with h | h | h | h <;> simp [h])
  obtain ⟨r, g, der, deg, dnr, dng, drg, hK1, hr⟩ := hrg
  refine ⟨r, g, den, der, deg, dnr, dng, drg, hK1, hr, ?_⟩
  -- the club {n, r, g} just after the first send
  have hc0 : IsClubAt adj (H.loc (m1 + 1)) p n r g :=
    H.club_after m1 hm1 p hp2 e n r g hmv1 hK1 hpe den der deg dnr dng drg
  have ae1 : H.act (m1 + 1) e := by
    have h := H.mv_next m1 hm1
    rw [hmv1] at h
    exact h
  have hm1s : m1 + 1 ≤ H.N := Nat.succ_le_of_lt hm1
  -- no vertex of the club is active just after the first send
  have hnot : ∀ v, (v = n ∨ v = r ∨ v = g) → ¬ H.act (m1 + 1) v :=
    H.club_not_act (m1 + 1) hm1s p hp2 n r g hc0
  have h13 : m1 + 1 < m2 := by
    apply Classical.byContradiction
    intro hlt
    have hm : m2 = m1 + 1 := by omega
    rw [hm] at a2n
    exact hnot n (Or.inl rfl) a2n
  by_cases hB : ∃ t, m1 < t ∧ t < m2 ∧ H.mv t = g
  · -- active once
    right
    obtain ⟨t, h1t, ht2, hmt⟩ := hB
    have htN : t < H.N := Nat.lt_trans ht2 hm2
    have agt : H.act t g := by
      have h := H.mv_act t htN
      rw [hmt] at h
      exact h
    have ht13 : m1 + 1 < t := by
      apply Classical.byContradiction
      intro hlt
      have hm : t = m1 + 1 := by omega
      rw [hm] at agt
      exact hnot g (Or.inr (Or.inr rfl)) agt
    obtain ⟨A, hA⟩ : ∃ A, t = A + 1 := ⟨t - 1, by omega⟩
    subst hA
    have hAN : A < H.N := Nat.lt_of_succ_lt htN
    -- the club {n, r, g} up to time A
    have hmA : ∀ u, m1 + 1 < u → u < A + 1 → H.mv u ≠ n ∧ H.mv u ≠ r ∧ H.mv u ≠ g := by
      intro u h1 h2
      refine ⟨un u (by omega), hr u (by omega) (by omega), ?_⟩
      intro h
      have := H.once u (A + 1) (by omega) htN (h.trans hmt.symm)
      omega
    have hcl1 := H.club_persist symm p hp2 n r g (m1 + 1) (A + 1) (Nat.le_of_lt htN) hc0 hmA
    have hcA : IsClubAt adj (H.loc A) p n r g := hcl1 A (by omega) (by omega)
    obtain ⟨hw1p, hKA⟩ := H.club_absorb symm A hAN p hp2 n r g hcA g (Or.inr (Or.inr rfl)) agt
    -- distinctness of w1 = mv A
    have w1n : H.mv A ≠ n := un A (by omega)
    have w1r : H.mv A ≠ r := hr A (by omega) hAN
    have w1g : H.mv A ≠ g := by
      intro h
      have := H.once A (A + 1) hAN htN (h.trans hmt.symm)
      omega
    -- g leaves: the club {w1, n, r}
    have lgA : H.loc (A + 1) g = p :=
      (H.act_part (A + 1) (Nat.le_of_lt htN) g (H.mv A) agt (H.mv_next A hAN)).trans hw1p
    have hKA' : ∀ z, H.act (A + 1) z ↔ (z = g ∨ z = H.mv A ∨ z = n ∨ z = r) := by
      intro z
      refine (hKA z).trans ⟨?_, ?_⟩ <;> (intro h; rcases h with h | h | h | h <;> simp [h])
    have hc2 : IsClubAt adj (H.loc (A + 1 + 1)) p (H.mv A) n r :=
      H.club_after (A + 1) htN p hp2 g (H.mv A) n r hmt hKA' lgA
        (fun h => w1g h.symm) (fun h => dng h.symm) (fun h => drg h.symm) w1n w1r dnr
    have hA2 : A + 1 + 1 < m2 := by
      apply Classical.byContradiction
      intro hlt
      have hm : m2 = A + 1 + 1 := by omega
      rw [hm] at a2n hm2'
      exact H.club_not_act (A + 1 + 1) hm2' p hp2 (H.mv A) n r hc2 n (Or.inr (Or.inl rfl)) a2n
    have hmB : ∀ u, A + 1 + 1 < u → u < m2 → H.mv u ≠ H.mv A ∧ H.mv u ≠ n ∧ H.mv u ≠ r := by
      intro u h1 h2
      refine ⟨?_, un u h2, hr u (by omega) (Nat.lt_trans h2 hm2)⟩
      intro h
      have := H.once u A (Nat.lt_trans h2 hm2) hAN h
      omega
    have hcl2 := H.club_persist symm p hp2 (H.mv A) n r (A + 1 + 1) m2 hm2' hc2 hmB
    obtain ⟨k, hk⟩ : ∃ k, m2 = k + 1 := ⟨m2 - 1, by omega⟩
    subst hk
    have hkN : k < H.N := Nat.lt_of_succ_lt hm2
    have hck : IsClubAt adj (H.loc k) p (H.mv A) n r := hcl2 k (by omega) (by omega)
    obtain ⟨_, hKk⟩ := H.club_absorb symm k hkN p hp2 (H.mv A) n r hck n (Or.inr (Or.inl rfl)) a2n
    refine ⟨H.mv A, H.mv k, A, k, by omega, by omega, rfl, rfl, hmt, rfl, w1n, w1r, w1g,
      ?_, ?_, ?_, hKA, ?_, ?_, ?_⟩
    · intro h
      have := H.once k (k + 1) hkN hm2 (h.trans hmv.symm)
      omega
    · exact hr k (by omega) hkN
    · intro h
      have := H.once k A hkN hAN h
      omega
    · intro z
      refine (hKk z).trans ⟨?_, ?_⟩ <;> (intro h; rcases h with h | h | h | h <;> simp [h])
    · intro u h1 h2
      exact hcl1 u (by omega) (by omega)
    · intro u h1 h2
      exact hcl2 u (by omega) h2
  · -- idle
    left
    have hg : ∀ t, m1 < t → t < m2 → H.mv t ≠ g := fun t h1 h2 h => hB ⟨t, h1, h2, h⟩
    have hmI : ∀ u, m1 + 1 < u → u < m2 → H.mv u ≠ n ∧ H.mv u ≠ r ∧ H.mv u ≠ g :=
      fun u h1 h2 => ⟨un u h2, hr u (by omega) (Nat.lt_trans h2 hm2), hg u (by omega) h2⟩
    have hcl := H.club_persist symm p hp2 n r g (m1 + 1) m2 hm2' hc0 hmI
    obtain ⟨k, hk⟩ : ∃ k, m2 = k + 1 := ⟨m2 - 1, by omega⟩
    subst hk
    have hkN : k < H.N := Nat.lt_of_succ_lt hm2
    have hck : IsClubAt adj (H.loc k) p n r g := hcl k (by omega) (by omega)
    obtain ⟨_, hKk⟩ := H.club_absorb symm k hkN p hp2 n r g hck n (Or.inl rfl) a2n
    refine ⟨H.mv k, k, rfl, rfl, ?_, ?_, ?_, hg, ?_, fun t h1 h2 => hcl t (by omega) h2⟩
    · intro h
      have := H.once (k + 1) k hm2 hkN (hmv.trans h)
      omega
    · exact fun h => hr k (by omega) hkN h.symm
    · exact fun h => hg k (by omega) (by omega) h.symm
    · intro z
      refine (hKk z).trans ⟨?_, ?_⟩ <;> (intro h; rcases h with h | h | h | h <;> simp [h])

end Konigsberg.Areas.Coloring.Mozhan
