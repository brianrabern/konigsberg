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

end BK9.Reverse.Eight
