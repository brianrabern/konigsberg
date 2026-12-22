import Seven.Eight

/-!
# Outside an 8-clique seven colours are needed, even without two of its contacts

`not_six_of_two_contacts` (no minimality): let `G` be not 8-colourable, `Q` a set of 8 vertices each
with at most two neighbours outside `Q`, such that no outside vertex has two neighbours in `Q`.  Let
`x₀`, `x₁` be non-adjacent outside neighbours of two different vertices `q₀`, `q₁` of `Q`.  Then the
graph without `Q`, `x₀` and `x₁` has no proper 6-colouring.

Proof: give `x₀` and `x₁` colour 0, the other outside neighbour of `q₀` colour 7, and everything else
its colour among 1,…,6.  Then `q₀` sees only 0 and 7, `q₁` sees 0 but not 7, and no other vertex of `Q`
sees 0.  So no colour is seen by all of `Q`, and no seven vertices of `Q` see the same two colours:
by `Attach.k8_alternative` the colouring extends to `Q`.

`outside_needs_seven`: the same for an 8-clique of a minimum-order counterexample, where the two
hypotheses on `Q` are `out_card_le` and `le_one_of_eight`.
-/

open Finset

namespace BK9.Reverse.Eight

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A colouring of the outside in which two vertices of `Q` see a colour `z` that no other vertex
of `Q` sees, one of the two sees only `z` and `s`, and the other does not see `s`, extends. -/
theorem colorable_of_marked {Q : Finset V} (hcard : Q.card = 8)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 2)
    (φ : V → Fin 8) (hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v)
    {q₀ q₁ : V} (h₀ : q₀ ∈ Q) (h₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁) (z s : Fin 8)
    (hz₀ : z ∈ Attach.seen G Q φ q₀) (hz₁ : z ∈ Attach.seen G Q φ q₁)
    (hz : ∀ p ∈ Q, p ≠ q₀ → p ≠ q₁ → z ∉ Attach.seen G Q φ p)
    (hs₀ : ∀ c ∈ Attach.seen G Q φ q₀, c = z ∨ c = s) (hs₁ : s ∉ Attach.seen G Q φ q₁) :
    G.Colorable 8 := by
  by_contra hG
  have third : ∀ S : Finset V, 3 ≤ S.card → ∃ p ∈ S, p ≠ q₀ ∧ p ≠ q₁ := by
    intro S hS3
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {q₀, q₁} := by
      intro p hp
      rw [mem_insert, mem_singleton]
      by_cases h : p = q₀
      · exact Or.inl h
      · exact Or.inr (hno p hp h)
    have h1 := card_le_card hsub
    have h2 : ({q₀, q₁} : Finset V).card ≤ 2 := card_le_two
    omega
  rcases Attach.k8_alternative Q hcard hout φ hφ hG with ⟨a, ha⟩ | ⟨S, hS, hS7, C, -, hC⟩
  · obtain ⟨p, hp, hp0, hp1⟩ := third Q (by omega)
    rcases hs₀ a (ha q₀ h₀) with h | h
    · exact hz p hp hp0 hp1 (h ▸ ha p hp)
    · exact hs₁ (h ▸ ha q₁ h₁)
  · have hin : q₀ ∈ S ∨ q₁ ∈ S := by
      by_contra hno
      push Not at hno
      have hsub : S ⊆ (Q.erase q₀).erase q₁ := by
        intro p hp
        rw [mem_erase, mem_erase]
        refine ⟨fun h => hno.2 ?_, fun h => hno.1 ?_, hS hp⟩
        · rw [← h]; exact hp
        · rw [← h]; exact hp
      have h1 := card_le_card hsub
      have h2 : ((Q.erase q₀).erase q₁).card = 6 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, h₁⟩), card_erase_of_mem h₀, hcard]
      omega
    obtain ⟨p, hpS, hp0, hp1⟩ := third S (by omega)
    have hzp : z ∉ Attach.seen G Q φ p := hz p (hS hpS) hp0 hp1
    rcases hin with h | h
    · exact hzp (by rw [hC p hpS, ← hC q₀ h]; exact hz₀)
    · exact hzp (by rw [hC p hpS, ← hC q₁ h]; exact hz₁)

/-- **Outside `Q`, without two non-adjacent contacts of different vertices of `Q`, six colours do
not suffice.** -/
theorem not_six_of_two_contacts {Q : Finset V} (hcard : Q.card = 8)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 2)
    (hle : ∀ v, v ∉ Q → ∀ p ∈ Q, ∀ p' ∈ Q, G.Adj p v → G.Adj p' v → p = p')
    (hG : ¬ G.Colorable 8)
    {q₀ q₁ x₀ x₁ : V} (h₀ : q₀ ∈ Q) (h₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁)
    (hx₀ : x₀ ∉ Q) (hx₁ : x₁ ∉ Q) (ha₀ : G.Adj q₀ x₀) (ha₁ : G.Adj q₁ x₁)
    (hx : ¬ G.Adj x₀ x₁) (γ : V → Fin 6)
    (hγ : ∀ u v, u ∉ Q → v ∉ Q → u ≠ x₀ → u ≠ x₁ → v ≠ x₀ → v ≠ x₁ → G.Adj u v → γ u ≠ γ v) :
    False := by
  obtain ⟨f, hf8, e1, e2, e3⟩ : ∃ f : V → ℕ, (∀ v, f v < 8) ∧
      (∀ v, (v = x₀ ∨ v = x₁) → f v = 0) ∧
      (∀ v, ¬ (v = x₀ ∨ v = x₁) → G.Adj q₀ v → f v = 7) ∧
      (∀ v, ¬ (v = x₀ ∨ v = x₁) → ¬ G.Adj q₀ v → f v = (γ v).val + 1) := by
    refine ⟨fun v => if v = x₀ ∨ v = x₁ then 0 else if G.Adj q₀ v then 7 else (γ v).val + 1,
      ?_, ?_, ?_, ?_⟩
    · intro v
      have hlt := (γ v).isLt
      dsimp only
      split_ifs <;> omega
    · intro v h
      dsimp only
      rw [if_pos h]
    · intro v h h'
      dsimp only
      rw [if_neg h, if_pos h']
    · intro v h h'
      dsimp only
      rw [if_neg h, if_neg h']
  obtain ⟨φ, hval⟩ : ∃ φ : V → Fin 8, ∀ v, (φ v).val = f v :=
    ⟨fun v => ⟨f v, hf8 v⟩, fun _ => rfl⟩
  have toF : ∀ {v : V} {c : Fin 8}, φ v = c → f v = c.val := by
    intro v c h
    rw [← hval v, h]
  have ofF : ∀ {v : V} {c : Fin 8}, f v = c.val → φ v = c := by
    intro v c h
    exact Fin.ext (by rw [hval v, h])
  have hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v := by
    intro u v hu hv huv heq
    have hf : f u = f v := by rw [← hval u, ← hval v, heq]
    have gu := (γ u).isLt
    have gv := (γ v).isLt
    by_cases cu : u = x₀ ∨ u = x₁
    · have h0 := e1 u cu
      by_cases cv : v = x₀ ∨ v = x₁
      · rcases cu with a | a <;> rcases cv with b | b
        · exact G.ne_of_adj huv (a.trans b.symm)
        · exact hx (by rw [← a, ← b]; exact huv)
        · exact hx (by rw [← a, ← b]; exact huv.symm)
        · exact G.ne_of_adj huv (a.trans b.symm)
      · by_cases av : G.Adj q₀ v
        · have := e2 v cv av
          omega
        · have := e3 v cv av
          omega
    · by_cases cv : v = x₀ ∨ v = x₁
      · have h0 := e1 v cv
        by_cases au : G.Adj q₀ u
        · have := e2 u cu au
          omega
        · have := e3 u cu au
          omega
      · by_cases au : G.Adj q₀ u
        · by_cases av : G.Adj q₀ v
          · have n1 : x₀ ∉ ({u, v} : Finset V) := by
              rw [mem_insert, mem_singleton]
              rintro (h | h)
              · exact cu (Or.inl h.symm)
              · exact cv (Or.inl h.symm)
            have n2 : u ∉ ({v} : Finset V) := by
              rw [mem_singleton]
              exact G.ne_of_adj huv
            have hc3 : ({x₀, u, v} : Finset V).card = 3 := by
              rw [card_insert_of_notMem n1, card_insert_of_notMem n2, card_singleton]
            have hsub : ({x₀, u, v} : Finset V) ⊆ univ.filter fun x => x ∉ Q ∧ G.Adj q₀ x := by
              intro w hw
              rw [mem_insert, mem_insert, mem_singleton] at hw
              rw [mem_filter]
              rcases hw with h | h | h
              · rw [h]; exact ⟨mem_univ _, hx₀, ha₀⟩
              · rw [h]; exact ⟨mem_univ _, hu, au⟩
              · rw [h]; exact ⟨mem_univ _, hv, av⟩
            have h1 := card_le_card hsub
            have h2 := hout q₀ h₀
            omega
          · have := e2 u cu au
            have := e3 v cv av
            omega
        · by_cases av : G.Adj q₀ v
          · have := e3 u cu au
            have := e2 v cv av
            omega
          · have h1 := e3 u cu au
            have h2 := e3 v cv av
            have hγ' : γ u ≠ γ v :=
              hγ u v hu hv (fun h => cu (Or.inl h)) (fun h => cu (Or.inr h))
                (fun h => cv (Or.inl h)) (fun h => cv (Or.inr h)) huv
            exact hγ' (Fin.ext (by omega))
  have z0 : ((⟨0, by omega⟩ : Fin 8)).val = 0 := rfl
  have s7 : ((⟨7, by omega⟩ : Fin 8)).val = 7 := rfl
  refine hG (colorable_of_marked hcard hout φ hφ h₀ h₁ hne ⟨0, by omega⟩ ⟨7, by omega⟩ ?_ ?_ ?_ ?_ ?_)
  · exact Attach.mem_seen.mpr ⟨x₀, hx₀, ha₀, ofF (by rw [z0]; exact e1 x₀ (Or.inl rfl))⟩
  · exact Attach.mem_seen.mpr ⟨x₁, hx₁, ha₁, ofF (by rw [z0]; exact e1 x₁ (Or.inr rfl))⟩
  · intro p hp hp0 hp1 hmem
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hmem
    have hfv : f v = 0 := by rw [toF hcol]
    have gv := (γ v).isLt
    by_cases cv : v = x₀ ∨ v = x₁
    · rcases cv with h | h
      · exact hp0 (hle v hv p hp q₀ h₀ hav (by rw [h]; exact ha₀))
      · exact hp1 (hle v hv p hp q₁ h₁ hav (by rw [h]; exact ha₁))
    · by_cases av : G.Adj q₀ v
      · have := e2 v cv av
        omega
      · have := e3 v cv av
        omega
  · intro c hc
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hc
    by_cases cv : v = x₀ ∨ v = x₁
    · left
      rw [← hcol]
      exact ofF (by rw [z0]; exact e1 v cv)
    · right
      rw [← hcol]
      exact ofF (by rw [s7]; exact e2 v cv hav)
  · intro hmem
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hmem
    have hfv : f v = 7 := by rw [toF hcol]
    have gv := (γ v).isLt
    by_cases cv : v = x₀ ∨ v = x₁
    · have := e1 v cv
      omega
    · by_cases av : G.Adj q₀ v
      · exact hne (hle v hv q₀ h₀ q₁ h₁ av hav)
      · have := e3 v cv av
        omega

/-- **In a minimum-order counterexample, the outside of an 8-clique needs seven colours even after
two non-adjacent contacts of different clique vertices are removed.** -/
theorem outside_needs_seven (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    {q₀ q₁ x₀ x₁ : V} (h₀ : q₀ ∈ Q) (h₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁)
    (hx₀ : x₀ ∉ Q) (hx₁ : x₁ ∉ Q) (ha₀ : G.Adj q₀ x₀) (ha₁ : G.Adj q₁ x₁)
    (hx : ¬ G.Adj x₀ x₁) (γ : V → Fin 6)
    (hγ : ∀ u v, u ∉ Q → v ∉ Q → u ≠ x₀ → u ≠ x₁ → v ≠ x₀ → v ≠ x₁ → G.Adj u v → γ u ≠ γ v) :
    False := by
  refine not_six_of_two_contacts hQ.card_eq (fun q hq => out_card_le g.degree_le hQ hq) ?_
    g.not_colorable h₀ h₁ hne hx₀ hx₁ ha₀ ha₁ hx γ hγ
  intro v hv p hp p' hp' hpv hp'v
  exact card_le_one.mp (le_one_of_eight g hQ hv) p (mem_filter.mpr ⟨hp, hpv.symm⟩) p'
    (mem_filter.mpr ⟨hp', hp'v.symm⟩)

/-- **Two contacts of different vertices of an 8-clique that are not adjacent exist.**  Otherwise one
contact of each vertex gives a second 8-clique, and a further contact has seven neighbours in it. -/
theorem exists_far_contacts (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) :
    ∃ q₀ ∈ Q, ∃ q₁ ∈ Q, q₀ ≠ q₁ ∧ ∃ x₀, x₀ ∉ Q ∧ ∃ x₁, x₁ ∉ Q ∧
      G.Adj q₀ x₀ ∧ G.Adj q₁ x₁ ∧ ¬ G.Adj x₀ x₁ := by
  by_contra hno
  have H : ∀ q₀ ∈ Q, ∀ q₁ ∈ Q, q₀ ≠ q₁ → ∀ x₀, x₀ ∉ Q → ∀ x₁, x₁ ∉ Q →
      G.Adj q₀ x₀ → G.Adj q₁ x₁ → G.Adj x₀ x₁ := by
    intro q₀ hq₀ q₁ hq₁ hne x₀ hx₀ x₁ hx₁ a₀ a₁
    by_contra hna
    exact hno ⟨q₀, hq₀, q₁, hq₁, hne, x₀, hx₀, x₁, hx₁, a₀, a₁, hna⟩
  have hex : ∀ q ∈ Q, ∃ x, x ∉ Q ∧ G.Adj q x := by
    intro q hq
    obtain ⟨x, hx⟩ := card_pos.mp (out_card_pos g hQ hq)
    rw [mem_filter] at hx
    exact ⟨x, hx.2.1, hx.2.2⟩
  choose! c hc using hex
  -- a vertex outside `Q` is adjacent to at most one vertex of `Q`
  have one : ∀ v, v ∉ Q → ∀ p ∈ Q, ∀ p' ∈ Q, G.Adj p v → G.Adj p' v → p = p' := by
    intro v hv p hp p' hp' hpv hp'v
    exact card_le_one.mp (le_one_of_eight g hQ hv) p (mem_filter.mpr ⟨hp, hpv.symm⟩) p'
      (mem_filter.mpr ⟨hp', hp'v.symm⟩)
  have cinj : ∀ q ∈ Q, ∀ q' ∈ Q, c q = c q' → q = q' := by
    intro q hq q' hq' h
    exact one (c q) (hc q hq).1 q hq q' hq' (hc q hq).2 (by rw [h]; exact (hc q' hq').2)
  have hQ' : G.IsNClique 8 (Q.image c) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      rw [mem_coe, mem_image] at ha hb
      obtain ⟨q, hq, rfl⟩ := ha
      obtain ⟨q', hq', rfl⟩ := hb
      have hqq : q ≠ q' := fun h => hab (by rw [h])
      exact H q hq q' hq' hqq (c q) (hc q hq).1 (c q') (hc q' hq').1 (hc q hq).2 (hc q' hq').2
    · rw [card_image_of_injOn, hQ.card_eq]
      intro q hq q' hq' h
      exact cinj q (mem_coe.mp hq) q' (mem_coe.mp hq') h
  -- some vertex of `Q` has a second contact
  have hsecond : ∃ q ∈ Q, ∃ y, y ∉ Q ∧ G.Adj q y ∧ y ≠ c q := by
    by_contra hnone
    have hall : ∀ q ∈ Q, ∀ y, y ∉ Q → G.Adj q y → y = c q := by
      intro q hq y hy hqy
      by_contra hyc
      exact hnone ⟨q, hq, y, hy, hqy, hyc⟩
    have hfil : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x) = {c q} := by
      intro q hq
      ext x
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hxQ, hadj⟩
        exact hall q hq x hxQ hadj
      · intro h
        rw [h]
        exact ⟨mem_univ _, (hc q hq).1, (hc q hq).2⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by rw [hQ.card_eq]; omega : 1 < Q.card)
    exact hab (low_unique g hQ ha hb (hfil a ha) (hfil b hb))
  obtain ⟨q, hq, y, hy, hqy, hyc⟩ := hsecond
  have hyQ' : y ∉ Q.image c := by
    intro hmem
    obtain ⟨q', hq', h⟩ := mem_image.mp hmem
    have hqq : q' = q := one y hy q' hq' q hq (by rw [← h]; exact (hc q' hq').2) hqy
    exact hyc (by rw [← h, hqq])
  have hQe : 1 < (Q.erase q).card := by
    rw [card_erase_of_mem hq, hQ.card_eq]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hQe
  rw [mem_erase] at ha hb
  have hya : G.Adj y (c a) :=
    H q hq a ha.2 (fun h => ha.1 h.symm) y hy (c a) (hc a ha.2).1 hqy (hc a ha.2).2
  have hyb : G.Adj y (c b) :=
    H q hq b hb.2 (fun h => hb.1 h.symm) y hy (c b) (hc b hb.2).1 hqy (hc b hb.2).2
  have hcab : c a = c b :=
    card_le_one.mp (le_one_of_eight g hQ' hyQ') (c a)
      (mem_filter.mpr ⟨mem_image_of_mem c ha.2, hya⟩) (c b)
      (mem_filter.mpr ⟨mem_image_of_mem c hb.2, hyb⟩)
  exact hab (cinj a ha.2 b hb.2 hcab)

/-- **The outside of an 8-clique of a minimum-order counterexample is not 6-colourable**, and stays
so after two suitable vertices are removed. -/
theorem outside_minus_two_not_six (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) :
    ∃ x₀ x₁, x₀ ∉ Q ∧ x₁ ∉ Q ∧ ¬ G.Adj x₀ x₁ ∧ ∀ γ : V → Fin 6,
      ∃ u v, u ∉ Q ∧ v ∉ Q ∧ u ≠ x₀ ∧ u ≠ x₁ ∧ v ≠ x₀ ∧ v ≠ x₁ ∧ G.Adj u v ∧ γ u = γ v := by
  obtain ⟨q₀, h₀, q₁, h₁, hne, x₀, hx₀, x₁, hx₁, a₀, a₁, hx⟩ := exists_far_contacts g hQ
  refine ⟨x₀, x₁, hx₀, hx₁, hx, fun γ => ?_⟩
  by_contra hno
  refine outside_needs_seven g hQ h₀ h₁ hne hx₀ hx₁ a₀ a₁ hx γ ?_
  intro u v hu hv hu0 hu1 hv0 hv1 huv heq
  exact hno ⟨u, v, hu, hv, hu0, hu1, hv0, hv1, huv, heq⟩

/-- **The outside of an 8-clique of a minimum-order counterexample is not 6-colourable.** -/
theorem outside_not_six (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q) (γ : V → Fin 6) :
    ∃ u v, u ∉ Q ∧ v ∉ Q ∧ G.Adj u v ∧ γ u = γ v := by
  obtain ⟨x₀, x₁, -, -, -, h⟩ := outside_minus_two_not_six g hQ
  obtain ⟨u, v, hu, hv, -, -, -, -, huv, heq⟩ := h γ
  exact ⟨u, v, hu, hv, huv, heq⟩

/-! ## The same for a 7-clique: one outside vertex with two to five neighbours in it -/

/-- **Outside a 7-set `Q`, without a vertex `x` that has at least two neighbours and at least two
non-neighbours in `Q`, six colours do not suffice**, provided some neighbour `q₀` of `x` in `Q` has a
further outside neighbour `y₀` that is not adjacent to all of `Q`.  No minimality.  Proof: colour `x`
with 0, `y₀` with 7, the rest with 1,…,6; then 0 is seen exactly by the neighbours of `x`, and `q₀`
sees 0, 7 and at most one more colour, so two colours seen by all of `Q` would be 7 and that one. -/
theorem not_six_of_shared_contact {Q : Finset V} (hcard : Q.card = 7)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 3)
    (hG : ¬ G.Colorable 8)
    {x y₀ q₀ q₀' p₁ p₂ r : V} (hx : x ∉ Q) (hy : y₀ ∉ Q) (hxy : y₀ ≠ x)
    (h₀ : q₀ ∈ Q) (h₀' : q₀' ∈ Q) (hq : q₀ ≠ q₀') (a₀ : G.Adj q₀ x) (a₀' : G.Adj q₀' x)
    (b₀ : G.Adj q₀ y₀)
    (hp₁ : p₁ ∈ Q) (hp₂ : p₂ ∈ Q) (hp : p₁ ≠ p₂) (n₁ : ¬ G.Adj p₁ x) (n₂ : ¬ G.Adj p₂ x)
    (hr : r ∈ Q) (nr : ¬ G.Adj r y₀) (γ : V → Fin 6)
    (hγ : ∀ u v, u ∉ Q → v ∉ Q → u ≠ x → v ≠ x → G.Adj u v → γ u ≠ γ v) : False := by
  obtain ⟨f, hf8, e1, e2, e3⟩ : ∃ f : V → ℕ, (∀ v, f v < 8) ∧
      (∀ v, v = x → f v = 0) ∧ (∀ v, v ≠ x → v = y₀ → f v = 7) ∧
      (∀ v, v ≠ x → v ≠ y₀ → f v = (γ v).val + 1) := by
    refine ⟨fun v => if v = x then 0 else if v = y₀ then 7 else (γ v).val + 1, ?_, ?_, ?_, ?_⟩
    · intro v
      have hlt := (γ v).isLt
      dsimp only
      split_ifs <;> omega
    · intro v h
      dsimp only
      rw [if_pos h]
    · intro v h h'
      dsimp only
      rw [if_neg h, if_pos h']
    · intro v h h'
      dsimp only
      rw [if_neg h, if_neg h']
  obtain ⟨φ, hval⟩ : ∃ φ : V → Fin 8, ∀ v, (φ v).val = f v :=
    ⟨fun v => ⟨f v, hf8 v⟩, fun _ => rfl⟩
  have toF : ∀ {v : V} {c : Fin 8}, φ v = c → f v = c.val := by
    intro v c h
    rw [← hval v, h]
  have ofF : ∀ {v : V} {c : Fin 8}, f v = c.val → φ v = c := by
    intro v c h
    exact Fin.ext (by rw [hval v, h])
  have hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v := by
    intro u v hu hv huv heq
    have hf : f u = f v := by rw [← hval u, ← hval v, heq]
    have gu := (γ u).isLt
    have gv := (γ v).isLt
    have huv' : u ≠ v := G.ne_of_adj huv
    by_cases cu : u = x
    · have h0 := e1 u cu
      have cv : v ≠ x := fun h => huv' (cu.trans h.symm)
      by_cases dv : v = y₀
      · have := e2 v cv dv
        omega
      · have := e3 v cv dv
        omega
    · by_cases du : u = y₀
      · have h7 := e2 u cu du
        by_cases cv : v = x
        · have := e1 v cv
          omega
        · have dv : v ≠ y₀ := fun h => huv' (du.trans h.symm)
          have := e3 v cv dv
          omega
      · have h1 := e3 u cu du
        by_cases cv : v = x
        · have := e1 v cv
          omega
        · by_cases dv : v = y₀
          · have := e2 v cv dv
            omega
          · have h2 := e3 v cv dv
            exact hγ u v hu hv cu cv huv (Fin.ext (by omega))
  have z0 : ((⟨0, by omega⟩ : Fin 8)).val = 0 := rfl
  have s7 : ((⟨7, by omega⟩ : Fin 8)).val = 7 := rfl
  -- colour 0 is seen exactly by the neighbours of `x`, colour 7 only by neighbours of `y₀`
  have F0 : ∀ q, (⟨0, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q → G.Adj q x := by
    intro q hmem
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hmem
    have hfv : f v = 0 := by rw [toF hcol]
    have gv := (γ v).isLt
    by_cases cv : v = x
    · rw [← cv]; exact hav
    · by_cases dv : v = y₀
      · have := e2 v cv dv
        omega
      · have := e3 v cv dv
        omega
  have F0' : ∀ q, G.Adj q x → (⟨0, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q := fun q h =>
    Attach.mem_seen.mpr ⟨x, hx, h, ofF (by rw [z0]; exact e1 x rfl)⟩
  have F7 : ∀ q, (⟨7, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q → G.Adj q y₀ := by
    intro q hmem
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hmem
    have hfv : f v = 7 := by rw [toF hcol]
    have gv := (γ v).isLt
    by_cases cv : v = x
    · have := e1 v cv
      omega
    · by_cases dv : v = y₀
      · rw [← dv]; exact hav
      · have := e3 v cv dv
        omega
  have F7' : (⟨7, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q₀ :=
    Attach.mem_seen.mpr ⟨y₀, hy, b₀, ofF (by rw [s7]; exact e2 y₀ hxy rfl)⟩
  have hzs : (⟨0, by omega⟩ : Fin 8) ≠ ⟨7, by omega⟩ := by
    intro h
    have h' := congrArg Fin.val h
    rw [z0, s7] at h'
    omega
  rcases Attach.k7_alternative Q hcard hout φ hφ hG with ⟨a, b, hab, hall⟩ | ⟨S, hS, hS6, C, -, hC⟩
  · have ha0 : a ≠ ⟨0, by omega⟩ := fun h => n₁ (F0 p₁ (h ▸ (hall p₁ hp₁).1))
    have hb0 : b ≠ ⟨0, by omega⟩ := fun h => n₁ (F0 p₁ (h ▸ (hall p₁ hp₁).2))
    have ha7 : a ≠ ⟨7, by omega⟩ := fun h => nr (F7 r (h ▸ (hall r hr).1))
    have hb7 : b ≠ ⟨7, by omega⟩ := fun h => nr (F7 r (h ▸ (hall r hr).2))
    have m1 : a ∉ ({b} : Finset (Fin 8)) := by
      rw [mem_singleton]; exact hab
    have m2 : (⟨7, by omega⟩ : Fin 8) ∉ ({a, b} : Finset (Fin 8)) := by
      rw [mem_insert, mem_singleton]
      rintro (h | h)
      · exact ha7 h.symm
      · exact hb7 h.symm
    have m3 : (⟨0, by omega⟩ : Fin 8) ∉ ({⟨7, by omega⟩, a, b} : Finset (Fin 8)) := by
      rw [mem_insert, mem_insert, mem_singleton]
      rintro (h | h | h)
      · exact hzs h
      · exact ha0 h.symm
      · exact hb0 h.symm
    have hc4 : ({⟨0, by omega⟩, ⟨7, by omega⟩, a, b} : Finset (Fin 8)).card = 4 := by
      rw [card_insert_of_notMem m3, card_insert_of_notMem m2, card_insert_of_notMem m1,
        card_singleton]
    have hsub : ({⟨0, by omega⟩, ⟨7, by omega⟩, a, b} : Finset (Fin 8)) ⊆ Attach.seen G Q φ q₀ := by
      intro c hc
      rw [mem_insert, mem_insert, mem_insert, mem_singleton] at hc
      rcases hc with h | h | h | h
      · rw [h]; exact F0' q₀ a₀
      · rw [h]; exact F7'
      · rw [h]; exact (hall q₀ h₀).1
      · rw [h]; exact (hall q₀ h₀).2
    have h1 := card_le_card hsub
    have h2 := Attach.card_seen_le (φ := φ) (hout q₀ h₀)
    omega
  · have two : ∀ u w, u ∈ Q → w ∈ Q → u ≠ w → u ∈ S ∨ w ∈ S := by
      intro u w hu hw huw
      by_contra hno
      push Not at hno
      have hsub : S ⊆ (Q.erase u).erase w := by
        intro p hp
        rw [mem_erase, mem_erase]
        refine ⟨fun h => hno.2 ?_, fun h => hno.1 ?_, hS hp⟩
        · rw [← h]; exact hp
        · rw [← h]; exact hp
      have h1 := card_le_card hsub
      have h2 : ((Q.erase u).erase w).card = 5 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨huw.symm, hw⟩), card_erase_of_mem hu, hcard]
      omega
    have seer : ∃ s ∈ S, G.Adj s x := by
      rcases two q₀ q₀' h₀ h₀' hq with h | h
      · exact ⟨q₀, h, a₀⟩
      · exact ⟨q₀', h, a₀'⟩
    have blind : ∃ p ∈ S, ¬ G.Adj p x := by
      rcases two p₁ p₂ hp₁ hp₂ hp with h | h
      · exact ⟨p₁, h, n₁⟩
      · exact ⟨p₂, h, n₂⟩
    obtain ⟨s, hsS, hsx⟩ := seer
    obtain ⟨p, hpS, hpx⟩ := blind
    exact hpx (F0 p (by rw [hC p hpS, ← hC s hsS]; exact F0' s hsx))

/-! ## Seven colours do not suffice either, when all contacts of one clique vertex are marked -/

/-- **Outside `Q`, without an independent set `Z` that contains every outside neighbour of some
`q₀ ∈ Q`, is seen by a second vertex `q₁` of `Q` and is not seen by a third vertex `p` of `Q`, seven
colours do not suffice.**  No minimality.  Proof: colour `Z` with 0 and the rest with 1,…,7.  Then
`q₀` sees only 0, so a colour seen by all of `Q` would be 0, which `p` does not see; and seven
vertices seeing the same two colours cannot include `q₀`, so they include both `q₁` and `p`. -/
theorem not_seven_of_full_mark {Q : Finset V} (hcard : Q.card = 8)
    (hout : ∀ q ∈ Q, (univ.filter fun x => x ∉ Q ∧ G.Adj q x).card ≤ 2)
    (hG : ¬ G.Colorable 8) (Z : Finset V) (hZ : ∀ a ∈ Z, ∀ b ∈ Z, ¬ G.Adj a b)
    {q₀ q₁ p x₀ x₁ : V} (h₀ : q₀ ∈ Q) (h₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁) (hp : p ∈ Q)
    (hfull : ∀ v, v ∉ Q → G.Adj q₀ v → v ∈ Z)
    (hx₀Q : x₀ ∉ Q) (a₀ : G.Adj q₀ x₀)
    (hx₁Q : x₁ ∉ Q) (hx₁ : x₁ ∈ Z) (a₁ : G.Adj q₁ x₁)
    (hpz : ∀ z ∈ Z, ¬ G.Adj p z) (γ : V → Fin 7)
    (hγ : ∀ u v, u ∉ Q → v ∉ Q → u ∉ Z → v ∉ Z → G.Adj u v → γ u ≠ γ v) : False := by
  obtain ⟨f, hf8, e1, e2⟩ : ∃ f : V → ℕ, (∀ v, f v < 8) ∧ (∀ v, v ∈ Z → f v = 0) ∧
      (∀ v, v ∉ Z → f v = (γ v).val + 1) := by
    refine ⟨fun v => if v ∈ Z then 0 else (γ v).val + 1, ?_, ?_, ?_⟩
    · intro v
      have hlt := (γ v).isLt
      dsimp only
      split_ifs <;> omega
    · intro v h
      dsimp only
      rw [if_pos h]
    · intro v h
      dsimp only
      rw [if_neg h]
  obtain ⟨φ, hval⟩ : ∃ φ : V → Fin 8, ∀ v, (φ v).val = f v :=
    ⟨fun v => ⟨f v, hf8 v⟩, fun _ => rfl⟩
  have toF : ∀ {v : V} {c : Fin 8}, φ v = c → f v = c.val := by
    intro v c h
    rw [← hval v, h]
  have ofF : ∀ {v : V} {c : Fin 8}, f v = c.val → φ v = c := by
    intro v c h
    exact Fin.ext (by rw [hval v, h])
  have hφ : ∀ u v, u ∉ Q → v ∉ Q → G.Adj u v → φ u ≠ φ v := by
    intro u v hu hv huv heq
    have hf : f u = f v := by rw [← hval u, ← hval v, heq]
    by_cases cu : u ∈ Z
    · by_cases cv : v ∈ Z
      · exact hZ u cu v cv huv
      · have := e1 u cu
        have := e2 v cv
        omega
    · by_cases cv : v ∈ Z
      · have := e2 u cu
        have := e1 v cv
        omega
      · have h1 := e2 u cu
        have h2 := e2 v cv
        exact hγ u v hu hv cu cv huv (Fin.ext (by omega))
  have z0 : ((⟨0, by omega⟩ : Fin 8)).val = 0 := rfl
  have F0 : ∀ q, (⟨0, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q → ∃ z ∈ Z, G.Adj q z := by
    intro q hmem
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hmem
    have hfv : f v = 0 := by rw [toF hcol]
    by_cases cv : v ∈ Z
    · exact ⟨v, cv, hav⟩
    · have := e2 v cv
      omega
  have F0' : ∀ q z, z ∉ Q → z ∈ Z → G.Adj q z →
      (⟨0, by omega⟩ : Fin 8) ∈ Attach.seen G Q φ q := fun q z hzQ hz h =>
    Attach.mem_seen.mpr ⟨z, hzQ, h, ofF (by rw [z0]; exact e1 z hz)⟩
  have hq0 : ∀ c ∈ Attach.seen G Q φ q₀, c = (⟨0, by omega⟩ : Fin 8) := by
    intro c hc
    obtain ⟨v, hv, hav, hcol⟩ := Attach.mem_seen.mp hc
    rw [← hcol]
    exact ofF (by rw [z0]; exact e1 v (hfull v hv hav))
  have hp0 : (⟨0, by omega⟩ : Fin 8) ∉ Attach.seen G Q φ p := by
    intro h
    obtain ⟨z, hz, hadj⟩ := F0 p h
    exact hpz z hz hadj
  have hpq : p ≠ q₀ := by
    intro h
    exact hp0 (by rw [h]; exact F0' q₀ x₀ hx₀Q (hfull x₀ hx₀Q a₀) a₀)
  rcases Attach.k8_alternative Q hcard hout φ hφ hG with ⟨a, ha⟩ | ⟨S, hS, hS7, C, hC2, hC⟩
  · have haz := hq0 a (ha q₀ h₀)
    exact hp0 (by rw [← haz]; exact ha p hp)
  · have hq0S : q₀ ∉ S := by
      intro hin
      have h1 : Attach.seen G Q φ q₀ ⊆ {(⟨0, by omega⟩ : Fin 8)} := by
        intro c hc
        rw [mem_singleton]
        exact hq0 c hc
      have h2 := card_le_card h1
      rw [hC q₀ hin, hC2, card_singleton] at h2
      omega
    have hSe : S = Q.erase q₀ := by
      apply eq_of_subset_of_card_le
      · intro s hs
        rw [mem_erase]
        exact ⟨fun h => hq0S (by rw [← h]; exact hs), hS hs⟩
      · have hc : (Q.erase q₀).card = 7 := by rw [card_erase_of_mem h₀, hcard]
        omega
    have hq1S : q₁ ∈ S := by
      rw [hSe, mem_erase]
      exact ⟨hne.symm, h₁⟩
    have hpS : p ∈ S := by
      rw [hSe, mem_erase]
      exact ⟨hpq, hp⟩
    exact hp0 (by rw [hC p hpS, ← hC q₁ hq1S]; exact F0' q₁ x₁ hx₁Q hx₁ a₁)

/-- The same for an 8-clique of a minimum-order counterexample. -/
theorem outside_minus_mark_not_seven (g : Minimum G) {Q : Finset V} (hQ : G.IsNClique 8 Q)
    (Z : Finset V) (hZ : ∀ a ∈ Z, ∀ b ∈ Z, ¬ G.Adj a b)
    {q₀ q₁ p x₀ x₁ : V} (h₀ : q₀ ∈ Q) (h₁ : q₁ ∈ Q) (hne : q₀ ≠ q₁) (hp : p ∈ Q)
    (hfull : ∀ v, v ∉ Q → G.Adj q₀ v → v ∈ Z)
    (hx₀Q : x₀ ∉ Q) (a₀ : G.Adj q₀ x₀)
    (hx₁Q : x₁ ∉ Q) (hx₁ : x₁ ∈ Z) (a₁ : G.Adj q₁ x₁)
    (hpz : ∀ z ∈ Z, ¬ G.Adj p z) (γ : V → Fin 7)
    (hγ : ∀ u v, u ∉ Q → v ∉ Q → u ∉ Z → v ∉ Z → G.Adj u v → γ u ≠ γ v) : False :=
  not_seven_of_full_mark hQ.card_eq (fun q hq => out_card_le g.degree_le hQ hq) g.not_colorable Z hZ
    h₀ h₁ hne hp hfull hx₀Q a₀ hx₁Q hx₁ a₁ hpz γ hγ

end BK9.Reverse.Eight
