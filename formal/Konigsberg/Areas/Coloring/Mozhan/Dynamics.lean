/-
(D): how the parts and the clubs of a move sequence change.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.  Core Lean only; the same
text is `lean/BK/Dynamics.lean` in the bkdb repository.  Everything here is derived from the
fields of `Hist` (`History.lean`); nothing is assumed beyond them.

* `Hist.unmoved_before`, `Hist.loc_const`, `Hist.loc_after`
        a vertex that moves at time `t` has not moved before; a vertex keeps its part while it does
        not move; after its move it stays where it went.
* `Hist.club_not_act`
        a K3 whole component of a 3-part is not the active component (which is a K4).
* `Hist.club_before`
        arrival: when a vertex moves into a 3-part, the new active component is that vertex
        together with a K3 that was a whole component of the part just before.
* `Hist.k4_of_send`
        hence every active K4 after time 0 is the last arrival plus a club, and the vertex that
        moves out of it is a member of the club.
* `Hist.club_step`
        persistence: a K3 whole component of a 3-part is, one step later, either still one, or the
        new active K4 together with the vertex that has just arrived.
* `Hist.club_absorb`, `Hist.club_persist`, `Hist.arrival`
        a club that meets the next active component has just been joined; a club stays a club as
        long as none of its vertices moves; every active component contains a vertex that does
        not move from then on (the start vertex, or the vertex that has just moved).
* `Hist.club_after` (in `History.lean`) is departure.
-/

import Konigsberg.Areas.Coloring.Mozhan.History

namespace Konigsberg.Areas.Coloring.Mozhan

open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

open Classical

variable {V : Type} {adj : V → V → Prop}

/-- A vertex that moves at time `t` has not moved before. -/
theorem Hist.unmoved_before (H : Hist adj) {t : Nat} (ht : t < H.N) {x : V} (hx : H.mv t = x) :
    ∀ s, s < t → H.mv s ≠ x := by
  intro s hs h
  have h1 := H.once s t (Nat.lt_trans hs ht) ht (h.trans hx.symm)
  exact absurd h1 (Nat.ne_of_lt hs)

/-- A vertex keeps its part while it does not move. -/
theorem Hist.loc_const (H : Hist adj) (x : V) (s : Nat) :
    ∀ t, s ≤ t → t ≤ H.N → (∀ r, s ≤ r → r < t → H.mv r ≠ x) → H.loc t x = H.loc s x := by
  intro t
  induction t with
  | zero =>
    intro hst _ _
    have h0 : s = 0 := Nat.le_zero.mp hst
    rw [h0]
  | succ k ih =>
    intro hst hk hm
    by_cases h : s = k + 1
    · rw [h]
    · have hsk : s ≤ k := by omega
      have hkN : k < H.N := hk
      have h1 := H.frame k hkN x (fun e => hm k hsk (Nat.lt_succ_self k) e.symm)
      rw [h1]
      exact ih hsk (Nat.le_of_lt hkN) (fun r hr hrk => hm r hr (Nat.lt_succ_of_lt hrk))

/-- After its move a vertex stays where it went. -/
theorem Hist.loc_after (H : Hist adj) {t : Nat} (ht : t < H.N) {x : V} (hx : H.mv t = x) :
    ∀ s, t < s → s ≤ H.N → H.loc s x = H.loc (t + 1) x := by
  intro s hts hs
  apply H.loc_const x (t + 1) s hts hs
  intro r hr hrs h
  have hrN : r < H.N := Nat.lt_of_lt_of_le hrs hs
  have h1 := H.once r t hrN ht (h.trans hx.symm)
  omega

theorem no_three_in_two {a b c y z : V} (ha : a = y ∨ a = z) (hb : b = y ∨ b = z)
    (hc : c = y ∨ c = z) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)
  · exact hac (ha.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hbc (hb.trans hc.symm)
  · exact hac (ha.trans hc.symm)
  · exact hab (ha.trans hb.symm)
  · exact hab (ha.trans hb.symm)

/-- A K3 whole component of a 3-part contains no vertex of the active component. -/
theorem Hist.club_not_act (H : Hist adj) (t : Nat) (ht : t ≤ H.N) (q : Fin 3) (hq2 : q ≠ 2)
    (x y z : V) (hc : IsClubAt adj (H.loc t) q x y z) :
    ∀ w, (w = x ∨ w = y ∨ w = z) → ¬ H.act t w := by
  obtain ⟨lx, ly, lz, _, _, _, hcomp⟩ := hc
  intro w hw aw
  have lw : H.loc t w = q := by
    rcases hw with h | h | h <;> rw [h] <;> assumption
  have lw2 : H.loc t w ≠ 2 := by rw [lw]; exact hq2
  obtain ⟨a, b, c, hwa, hwb, hwc, hab, hac, hbc, hK⟩ := H.act_four t ht w aw lw2
  have key : ∀ v, H.act t v → w ≠ v → (v = x ∨ v = y ∨ v = z) := by
    intro v av hwv
    apply Classical.byContradiction
    intro hn
    have lv : H.loc t v = q := (H.act_part t ht v w av aw).trans lw
    exact hcomp w v lw lv hw hn (H.act_clique t ht w v aw av lw2 hwv)
  have ka := key a ((hK a).2 (Or.inr (Or.inl rfl))) hwa
  have kb := key b ((hK b).2 (Or.inr (Or.inr (Or.inl rfl)))) hwb
  have kc := key c ((hK c).2 (Or.inr (Or.inr (Or.inr rfl)))) hwc
  rcases hw with h | h | h
  · have fa : a = y ∨ a = z := ka.resolve_left (fun e => hwa (h.trans e.symm))
    have fb : b = y ∨ b = z := kb.resolve_left (fun e => hwb (h.trans e.symm))
    have fc : c = y ∨ c = z := kc.resolve_left (fun e => hwc (h.trans e.symm))
    exact no_three_in_two fa fb fc hab hac hbc
  · have g : ∀ v, (v = x ∨ v = y ∨ v = z) → w ≠ v → v = x ∨ v = z := by
      intro v hv hwv
      rcases hv with e | e | e
      · exact Or.inl e
      · exact absurd (h.trans e.symm) hwv
      · exact Or.inr e
    exact no_three_in_two (g a ka hwa) (g b kb hwb) (g c kc hwc) hab hac hbc
  · have g : ∀ v, (v = x ∨ v = y ∨ v = z) → w ≠ v → v = x ∨ v = y := by
      intro v hv hwv
      rcases hv with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd (h.trans e.symm) hwv
    exact no_three_in_two (g a ka hwa) (g b kb hwb) (g c kc hwc) hab hac hbc

/-- **(D), arrival.**  When a vertex moves into the 3-part `q`, the new active component is that
vertex together with a K3 that was a whole component of `q` just before. -/
theorem Hist.club_before (H : Hist adj) (t : Nat) (ht : t < H.N) (q : Fin 3) (hq2 : q ≠ 2)
    (hto : H.loc (t + 1) (H.mv t) = q) :
    ∃ a b c, H.mv t ≠ a ∧ H.mv t ≠ b ∧ H.mv t ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ z, H.act (t + 1) z ↔ (z = H.mv t ∨ z = a ∨ z = b ∨ z = c)) ∧
      IsClubAt adj (H.loc t) q a b c := by
  have ht' : t + 1 ≤ H.N := Nat.succ_le_of_lt ht
  have ax : H.act (t + 1) (H.mv t) := H.mv_next t ht
  have lx2 : H.loc (t + 1) (H.mv t) ≠ 2 := by rw [hto]; exact hq2
  obtain ⟨a, b, c, hxa, hxb, hxc, hab, hac, hbc, hK⟩ := H.act_four (t + 1) ht' (H.mv t) ax lx2
  have aa : H.act (t + 1) a := (hK a).2 (Or.inr (Or.inl rfl))
  have ab : H.act (t + 1) b := (hK b).2 (Or.inr (Or.inr (Or.inl rfl)))
  have ac : H.act (t + 1) c := (hK c).2 (Or.inr (Or.inr (Or.inr rfl)))
  have l1 : ∀ w, H.act (t + 1) w → H.loc (t + 1) w = q :=
    fun w aw => (H.act_part (t + 1) ht' w (H.mv t) aw ax).trans hto
  have l0 : ∀ w, H.act (t + 1) w → H.mv t ≠ w → H.loc t w = q := by
    intro w aw hw
    have h := H.frame t ht w (fun e => hw e.symm)
    exact h.symm.trans (l1 w aw)
  have n2 : ∀ w, H.act (t + 1) w → H.loc (t + 1) w ≠ 2 := by
    intro w aw
    rw [l1 w aw]
    exact hq2
  have hxout : H.loc t (H.mv t) ≠ q := by
    intro h
    exact H.mv_loc t ht (hto.trans h.symm)
  refine ⟨a, b, c, hxa, hxb, hxc, hab, hac, hbc, hK, l0 a aa hxa, l0 b ab hxb, l0 c ac hxc,
    H.act_clique (t + 1) ht' a b aa ab (n2 a aa) hab,
    H.act_clique (t + 1) ht' a c aa ac (n2 a aa) hac,
    H.act_clique (t + 1) ht' b c ab ac (n2 b ab) hbc, ?_⟩
  intro z s hz hs hT hnT hadj
  have hsx : s ≠ H.mv t := by
    intro h
    rw [h] at hs
    exact hxout hs
  have ls : H.loc (t + 1) s = q := (H.frame t ht s hsx).trans hs
  have az : H.act (t + 1) z := by
    rcases hT with h | h | h
    · rw [h]; exact aa
    · rw [h]; exact ab
    · rw [h]; exact ac
  have as : H.act (t + 1) s := H.act_closed (t + 1) ht' z s az (ls.trans (l1 z az).symm) hadj
  rcases (hK s).1 as with h | h | h | h
  · exact hsx h
  · exact hnT (Or.inl h)
  · exact hnT (Or.inr (Or.inl h))
  · exact hnT (Or.inr (Or.inr h))

/-- Every active K4 after time 0 is the last arrival plus a club, and the vertex that moves out
of it is a member of the club. -/
theorem Hist.k4_of_send (H : Hist adj) (t : Nat) (ht : t + 1 < H.N) (q : Fin 3) (hq2 : q ≠ 2)
    (hl : H.loc (t + 1) (H.mv (t + 1)) = q) :
    ∃ a b c, H.mv t ≠ a ∧ H.mv t ≠ b ∧ H.mv t ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ z, H.act (t + 1) z ↔ (z = H.mv t ∨ z = a ∨ z = b ∨ z = c)) ∧
      IsClubAt adj (H.loc t) q a b c ∧
      (H.mv (t + 1) = a ∨ H.mv (t + 1) = b ∨ H.mv (t + 1) = c) := by
  have ht0 : t < H.N := Nat.lt_of_succ_lt ht
  have ht' : t + 1 ≤ H.N := Nat.le_of_lt ht
  have am : H.act (t + 1) (H.mv (t + 1)) := H.mv_act (t + 1) ht
  have ax : H.act (t + 1) (H.mv t) := H.mv_next t ht0
  have hto : H.loc (t + 1) (H.mv t) = q := (H.act_part (t + 1) ht' _ _ ax am).trans hl
  obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, hK, hclub⟩ := H.club_before t ht0 q hq2 hto
  refine ⟨a, b, c, h1, h2, h3, h4, h5, h6, hK, hclub, ?_⟩
  rcases (hK (H.mv (t + 1))).1 am with h | h | h | h
  · have := H.once (t + 1) t ht ht0 h
    omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **(D), persistence.**  A K3 whole component `{x, y, z}` of the 3-part `q` is, one step later,
either still a K3 whole component of `q`, or the vertex that has just moved arrived next to it
and the new active component is that vertex with `x, y, z`. -/
theorem Hist.club_step (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (t : Nat) (ht : t < H.N)
    (q : Fin 3) (hq2 : q ≠ 2) (x y z : V) (hc : IsClubAt adj (H.loc t) q x y z) :
    IsClubAt adj (H.loc (t + 1)) q x y z ∨
    (H.loc (t + 1) (H.mv t) = q ∧
      ∀ w, H.act (t + 1) w ↔ (w = H.mv t ∨ w = x ∨ w = y ∨ w = z)) := by
  have ht' : t + 1 ≤ H.N := Nat.succ_le_of_lt ht
  have htN : t ≤ H.N := Nat.le_of_lt ht
  have hna := H.club_not_act t htN q hq2 x y z hc
  obtain ⟨lx, ly, lz, hxy, hxz, hyz, hcomp⟩ := hc
  have hm : ∀ w, (w = x ∨ w = y ∨ w = z) → w ≠ H.mv t := by
    intro w hw e
    rw [e] at hw
    exact hna (H.mv t) hw (H.mv_act t ht)
  have lx' : H.loc (t + 1) x = q := (H.frame t ht x (hm x (Or.inl rfl))).trans lx
  have ly' : H.loc (t + 1) y = q := (H.frame t ht y (hm y (Or.inr (Or.inl rfl)))).trans ly
  have lz' : H.loc (t + 1) z = q := (H.frame t ht z (hm z (Or.inr (Or.inr rfl)))).trans lz
  by_cases h : H.loc (t + 1) (H.mv t) = q ∧ (adj (H.mv t) x ∨ adj (H.mv t) y ∨ adj (H.mv t) z)
  · -- arrival
    right
    obtain ⟨hto, hadj⟩ := h
    have am : H.act (t + 1) (H.mv t) := H.mv_next t ht
    have cl : ∀ u v, H.act (t + 1) u → H.loc (t + 1) u = q → H.loc (t + 1) v = q → adj u v →
        H.act (t + 1) v :=
      fun u v au lu lv huv => H.act_closed (t + 1) ht' u v au (lv.trans lu.symm) huv
    have axyz : H.act (t + 1) x ∧ H.act (t + 1) y ∧ H.act (t + 1) z := by
      rcases hadj with h1 | h1 | h1
      · have ax := cl _ x am hto lx' h1
        exact ⟨ax, cl x y ax lx' ly' hxy, cl x z ax lx' lz' hxz⟩
      · have ay := cl _ y am hto ly' h1
        have ax := cl y x ay ly' lx' (symm x y hxy)
        exact ⟨ax, ay, cl y z ay ly' lz' hyz⟩
      · have az := cl _ z am hto lz' h1
        have ax := cl z x az lz' lx' (symm x z hxz)
        exact ⟨ax, cl z y az lz' ly' (symm y z hyz), az⟩
    refine ⟨hto, fun w => ⟨?_, ?_⟩⟩
    · intro aw
      by_cases hw : w = H.mv t
      · exact Or.inl hw
      · right
        apply Classical.byContradiction
        intro hn
        have lw' : H.loc (t + 1) w = q := (H.act_part (t + 1) ht' w _ aw am).trans hto
        have lw : H.loc t w = q := (H.frame t ht w hw).symm.trans lw'
        have hxw : x ≠ w := fun e => hn (Or.inl e.symm)
        have n2 : H.loc (t + 1) x ≠ 2 := by rw [lx']; exact hq2
        exact hcomp x w lx lw (Or.inl rfl) hn (H.act_clique (t + 1) ht' x w axyz.1 aw n2 hxw)
    · intro hw
      rcases hw with e | e | e | e
      · rw [e]; exact am
      · rw [e]; exact axyz.1
      · rw [e]; exact axyz.2.1
      · rw [e]; exact axyz.2.2
  · -- not touched
    left
    refine ⟨lx', ly', lz', hxy, hxz, hyz, ?_⟩
    intro u s hu hs hT hnT huv
    by_cases hsm : s = H.mv t
    · apply h
      rw [hsm] at hs huv
      refine ⟨hs, ?_⟩
      rcases hT with e | e | e
      · rw [e] at huv; exact Or.inl (symm _ _ huv)
      · rw [e] at huv; exact Or.inr (Or.inl (symm _ _ huv))
      · rw [e] at huv; exact Or.inr (Or.inr (symm _ _ huv))
    · have ls : H.loc t s = q := (H.frame t ht s hsm).symm.trans hs
      have lu : H.loc t u = q := by
        rcases hT with e | e | e <;> rw [e] <;> assumption
      exact hcomp u s lu ls hT hnT huv

/-- A club that contains a vertex of the next active component has just been joined: the new
active component is the vertex that moved together with the club. -/
theorem Hist.club_absorb (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (t : Nat) (ht : t < H.N)
    (q : Fin 3) (hq2 : q ≠ 2) (x y z : V) (hc : IsClubAt adj (H.loc t) q x y z)
    (v : V) (hv : v = x ∨ v = y ∨ v = z) (av : H.act (t + 1) v) :
    H.loc (t + 1) (H.mv t) = q ∧
      ∀ w, H.act (t + 1) w ↔ (w = H.mv t ∨ w = x ∨ w = y ∨ w = z) := by
  rcases H.club_step symm t ht q hq2 x y z hc with h | h
  · exact absurd av (H.club_not_act (t + 1) (Nat.succ_le_of_lt ht) q hq2 x y z h v hv)
  · exact h

/-- A club stays a club as long as none of its three vertices moves. -/
theorem Hist.club_persist (H : Hist adj) (symm : ∀ x y, adj x y → adj y x) (q : Fin 3)
    (hq2 : q ≠ 2) (x y z : V) (s t' : Nat) (ht' : t' ≤ H.N)
    (hc : IsClubAt adj (H.loc s) q x y z)
    (hm : ∀ u, s < u → u < t' → H.mv u ≠ x ∧ H.mv u ≠ y ∧ H.mv u ≠ z) :
    ∀ t, s ≤ t → t < t' → IsClubAt adj (H.loc t) q x y z := by
  have key : ∀ k, s + k < t' → IsClubAt adj (H.loc (s + k)) q x y z := by
    intro k
    induction k with
    | zero => intro _; exact hc
    | succ j ih =>
      intro hj
      have hj' : s + j < t' := by omega
      have htN : s + j < H.N := Nat.lt_of_lt_of_le hj' ht'
      rcases H.club_step symm (s + j) htN q hq2 x y z (ih hj') with h | ⟨_, hK⟩
      · exact h
      · exfalso
        have ht1 : s + j + 1 < H.N := Nat.lt_of_lt_of_le hj ht'
        obtain ⟨nx, ny, nz⟩ := hm (s + j + 1) (by omega) hj
        rcases (hK _).1 (H.mv_act (s + j + 1) ht1) with h | h | h | h
        · have := H.once _ _ ht1 htN h
          omega
        · exact nx h
        · exact ny h
        · exact nz h
  intro t hst htt
  obtain ⟨k, hk⟩ : ∃ k, t = s + k := ⟨t - s, by omega⟩
  subst hk
  exact key k htt

/-- At every time the active component contains a vertex that does not move from then on: the
start vertex at time 0, afterwards the vertex that has just moved. -/
theorem Hist.arrival (H : Hist adj) (t : Nat) (ht : t ≤ H.N) :
    ∃ ar, H.act t ar ∧ ∀ u, t ≤ u → u < H.N → H.mv u ≠ ar := by
  cases t with
  | zero => exact ⟨H.start, H.start_act, fun u _ hu => H.start_fixed u hu⟩
  | succ k =>
    have hk : k < H.N := ht
    refine ⟨H.mv k, H.mv_next k hk, ?_⟩
    intro u hku hu h
    have := H.once u k hu hk h
    omega

end Konigsberg.Areas.Coloring.Mozhan
