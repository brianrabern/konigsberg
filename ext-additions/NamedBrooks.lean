import BK9

/-!
# Brooks' theorem with named forbidden colours

Lists of the form "a palette `P`, or `P` minus one colour", where adjacent vertices never have the same
colour removed.  If every list is at least as long as the degree, a connected graph is colourable from
such lists unless it is a complete graph on `|P| + 1` vertices with no colour removed
(`named_brooks`, for `|P| ≥ 3`).  So the obstruction is the same as in Brooks' theorem.

This is a special case of the degree-choosability theorem of Borodin and of Erdős, Rubin and Taylor.
The proof here uses only the greedy lemmas of `BK9/Brooks.lean`:

* a vertex whose removal leaves the graph connected has a list contained in the list of each neighbour
  (`listCol_of_diff`);
* if some vertex is a cut vertex, take a separation with a smallest side `S` at a cut vertex `w`.  No
  vertex of `S` is a cut vertex, so by the first point all lists on `S ∪ {w}` are the whole palette.
  Colour `S ∪ {w}` and the rest separately and exchange two colours on `S ∪ {w}` so that they agree
  at `w` (`listCol_of_sep`);
* if no vertex is a cut vertex, all lists are the whole palette and Brooks' theorem applies.
-/

open Finset Relation

namespace BK9.NamedBrooks

open GallaiForest

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `S` is a nonempty union of components of `G[B] - w`, and not all of `B - w`. -/
structure Sep (G : SimpleGraph V) (B : Finset V) (w : V) (S : Finset V) : Prop where
  sub : S ⊆ B.erase w
  ne : S.Nonempty
  other : ∃ b ∈ B.erase w, b ∉ S
  closed : ∀ u ∈ S, ∀ v ∈ B.erase w, v ∉ S → ¬ G.Adj u v

/-- A vertex whose removal disconnects `B` has a separation. -/
theorem sep_of_not_conn {B : Finset V} {w : V} (h : ¬ ConnOn G (B.erase w)) :
    ∃ S, Sep G B w S := by
  classical
  unfold ConnOn at h
  push Not at h
  obtain ⟨u, hu, v, hv, hnr⟩ := h
  refine ⟨(B.erase w).filter (fun z => Reach G (B.erase w) u z), filter_subset _ _,
    ⟨u, mem_filter.mpr ⟨hu, ReflTransGen.refl⟩⟩, ⟨v, hv, fun h' => hnr (mem_filter.mp h').2⟩, ?_⟩
  intro a ha b hb hbS hab
  exact hbS (mem_filter.mpr ⟨hb, ReflTransGen.tail (mem_filter.mp ha).2 ⟨hab, hb⟩⟩)

/-- The other side of a separation. -/
theorem Sep.compl {B S : Finset V} {w : V} (h : Sep G B w S) : Sep G B w (B.erase w \ S) := by
  obtain ⟨b, hb, hbS⟩ := h.other
  obtain ⟨s, hs⟩ := h.ne
  refine ⟨sdiff_subset, ⟨b, mem_sdiff.mpr ⟨hb, hbS⟩⟩,
    ⟨s, h.sub hs, fun h' => (mem_sdiff.mp h').2 hs⟩, ?_⟩
  intro u hu v hv hvS huv
  have hvS' : v ∈ S := by
    by_contra hvS'
    exact hvS (mem_sdiff.mpr ⟨hv, hvS'⟩)
  exact h.closed v hvS' u (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2 huv.symm

/-- If `B` has a cut vertex, it is colourable from the lists. -/
theorem listCol_of_sep {B : Finset V} (hc : ConnOn G B) {P : Finset ℕ} {L : V → Finset ℕ}
    (hsub : ∀ v ∈ B, L v ⊆ P) (htight : ∀ v ∈ B, degIn G B v ≤ (L v).card)
    (h2 : ∀ v ∈ B, 2 ≤ (L v).card)
    (hF : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → L u ≠ P → ¬ L v ⊆ L u) :
    ∀ n : ℕ, ∀ w ∈ B, ∀ S : Finset V, S.card = n → Sep G B w S → ListCol G B L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw S hn hS
    have hSB : S ⊆ B := fun x hx => (mem_erase.mp (hS.sub hx)).2
    have hwS : w ∉ S := fun h => (mem_erase.mp (hS.sub h)).1 rfl
    by_cases hall : ∀ y ∈ S, ConnOn G (B.erase y)
    · -- no vertex of `S` is a cut vertex
      by_cases hcol : ListCol G B L
      · exact hcol
      have hge : ∀ v ∈ B, (L v).card ≤ degIn G B v := by
        intro v hv
        by_contra hlt
        exact hcol (listCol_of_surplus hc htight hv (by omega))
      have hG2 : ∀ y ∈ S, ∀ u ∈ B, G.Adj y u → L y ⊆ L u := by
        intro y hy u hu hyu a ha
        by_contra ha'
        exact hcol (listCol_of_diff htight (hSB hy) hu hyu (hall y hy) ha ha')
      have hSP : ∀ y ∈ S, L y = P := by
        intro y hy
        by_contra hne
        have hyB := hSB hy
        have hsubw : anchors G B y ⊆ {w} := by
          intro u hu
          obtain ⟨huB, hyu⟩ := mem_anchors.mp hu
          by_contra huw
          have huw' : u ≠ w := fun e => huw (mem_singleton.mpr e)
          by_cases huS : u ∈ S
          · exact hF y hyB u huB hyu hne (hG2 u huS y hyB hyu.symm)
          · exact hS.closed y hy u (mem_erase.mpr ⟨huw', huB⟩) huS hyu
        have h1 := card_le_card hsubw
        rw [card_singleton] at h1
        have h3 := hge y hyB
        have h4 := h2 y hyB
        unfold degIn at h3
        omega
      obtain ⟨b, hb, hbS⟩ := hS.other
      obtain ⟨z, hzS, v, hvB, hvS, hzv⟩ := exists_crossing hc hSB hS.ne (mem_erase.mp hb).2 hbS
      have hvw : v = w := by
        by_contra hvw
        exact hS.closed z hzS v (mem_erase.mpr ⟨hvw, hvB⟩) hvS hzv
      rw [hvw] at hzv
      have hwP : L w = P := by
        by_contra hne
        exact hF w hw z (hSB hzS) hzv.symm hne (hG2 z hzS w hw hzv)
      obtain ⟨f2, hf2L, hf2⟩ := listCol_sdiff hc hSB hS.ne htight
      have hTB : B.erase w \ S ⊆ B := fun x hx => (mem_erase.mp (mem_sdiff.mp hx).1).2
      obtain ⟨f1, hf1L, hf1⟩ := listCol_sdiff hc hTB ⟨b, mem_sdiff.mpr ⟨hb, hbS⟩⟩ htight
      have hw2 : w ∈ B \ S := mem_sdiff.mpr ⟨hw, hwS⟩
      have hw1 : w ∈ B \ (B.erase w \ S) :=
        mem_sdiff.mpr ⟨hw, fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl⟩
      have hS1 : ∀ x ∈ S, x ∈ B \ (B.erase w \ S) := fun x hx =>
        mem_sdiff.mpr ⟨hSB hx, fun h => (mem_sdiff.mp h).2 hx⟩
      have ha : f1 w ∈ P := hsub w hw (hf1L w hw1)
      have hb' : f2 w ∈ P := hsub w hw (hf2L w hw2)
      refine ⟨fun x => if x ∈ S then Equiv.swap (f1 w) (f2 w) (f1 x) else f2 x, ?_, ?_⟩
      · intro x hx
        show (if x ∈ S then Equiv.swap (f1 w) (f2 w) (f1 x) else f2 x) ∈ L x
        by_cases hxS : x ∈ S
        · have hx1 : f1 x ∈ P := hsub x hx (hf1L x (hS1 x hxS))
          rw [if_pos hxS, hSP x hxS, Equiv.swap_apply_def]
          split_ifs
          · exact hb'
          · exact ha
          · exact hx1
        · rw [if_neg hxS]
          exact hf2L x (mem_sdiff.mpr ⟨hx, hxS⟩)
      · intro x hx y hy hxy
        show (if x ∈ S then Equiv.swap (f1 w) (f2 w) (f1 x) else f2 x) ≠
          (if y ∈ S then Equiv.swap (f1 w) (f2 w) (f1 y) else f2 y)
        by_cases hxS : x ∈ S
        · by_cases hyS : y ∈ S
          · rw [if_pos hxS, if_pos hyS]
            exact fun h => hf1 x (hS1 x hxS) y (hS1 y hyS) hxy
              ((Equiv.swap (f1 w) (f2 w)).injective h)
          · have hyw : y = w := by
              by_contra hyw
              exact hS.closed x hxS y (mem_erase.mpr ⟨hyw, hy⟩) hyS hxy
            rw [if_pos hxS, if_neg hyS]
            intro h
            rw [hyw] at h hxy
            have h' : Equiv.swap (f1 w) (f2 w) (f1 x) = Equiv.swap (f1 w) (f2 w) (f1 w) := by
              rw [Equiv.swap_apply_left]
              exact h
            exact hf1 x (hS1 x hxS) w hw1 hxy ((Equiv.swap (f1 w) (f2 w)).injective h')
        · by_cases hyS : y ∈ S
          · have hxw : x = w := by
              by_contra hxw
              exact hS.closed y hyS x (mem_erase.mpr ⟨hxw, hx⟩) hxS hxy.symm
            rw [if_neg hxS, if_pos hyS]
            intro h
            rw [hxw] at h hxy
            have h' : Equiv.swap (f1 w) (f2 w) (f1 w) = Equiv.swap (f1 w) (f2 w) (f1 y) := by
              rw [Equiv.swap_apply_left]
              exact h
            exact hf1 w hw1 y (hS1 y hyS) hxy ((Equiv.swap (f1 w) (f2 w)).injective h')
          · rw [if_neg hxS, if_neg hyS]
            exact hf2 x (mem_sdiff.mpr ⟨hx, hxS⟩) y (mem_sdiff.mpr ⟨hy, hyS⟩) hxy
    · -- some vertex `y` of `S` is a cut vertex: a smaller separation at `y`
      push Not at hall
      obtain ⟨y, hyS, hny⟩ := hall
      have hyB : y ∈ B := hSB hyS
      have hyw : y ≠ w := (mem_erase.mp (hS.sub hyS)).1
      obtain ⟨S0, hS0⟩ := sep_of_not_conn hny
      obtain ⟨S', hS', hwS'⟩ : ∃ S', Sep G B y S' ∧ w ∉ S' := by
        by_cases hw0 : w ∈ S0
        · exact ⟨B.erase y \ S0, hS0.compl, fun h => (mem_sdiff.mp h).2 hw0⟩
        · exact ⟨S0, hS0, hw0⟩
      by_cases hemp : ∃ z ∈ S', z ∈ S
      · have hS1 : Sep G B y (S'.filter fun z => z ∈ S) := by
          refine ⟨fun z hz => hS'.sub (mem_filter.mp hz).1, ?_,
            ⟨w, mem_erase.mpr ⟨hyw.symm, hw⟩, fun h => hwS' (mem_filter.mp h).1⟩, ?_⟩
          · obtain ⟨z, hz1, hz2⟩ := hemp
            exact ⟨z, mem_filter.mpr ⟨hz1, hz2⟩⟩
          · intro u hu v hv hvS1 huv
            obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
            have hv1 : v ∈ S' := by
              by_contra hv1
              exact hS'.closed u hu1 v hv hv1 huv
            have hv2 : v ∈ S := by
              by_contra hv2
              have hvw : v ≠ w := fun e => hwS' (by rw [← e]; exact hv1)
              exact hS.closed u hu2 v (mem_erase.mpr ⟨hvw, (mem_erase.mp hv).2⟩) hv2 huv
            exact hvS1 (mem_filter.mpr ⟨hv1, hv2⟩)
        have hsubE : (S'.filter fun z => z ∈ S) ⊆ S.erase y := fun z hz =>
          mem_erase.mpr ⟨fun e => (mem_erase.mp (hS'.sub (mem_filter.mp hz).1)).1 e,
            (mem_filter.mp hz).2⟩
        have h1 := card_le_card hsubE
        rw [card_erase_of_mem hyS] at h1
        have h3 : 0 < S.card := card_pos.mpr ⟨y, hyS⟩
        exact ih _ (by omega) y hyB _ rfl hS1
      · exfalso
        push Not at hemp
        obtain ⟨u, hu, v, hvB, hvS', huv⟩ := exists_crossing hc
          (fun z hz => (mem_erase.mp (hS'.sub hz)).2) hS'.ne hyB
          (fun h => (mem_erase.mp (hS'.sub h)).1 rfl)
        by_cases hvy : v = y
        · have huw : u ≠ w := fun e => hwS' (by rw [← e]; exact hu)
          have huB := (mem_erase.mp (hS'.sub hu)).2
          rw [hvy] at huv
          exact hS.closed y hyS u (mem_erase.mpr ⟨huw, huB⟩) (hemp u hu) huv.symm
        · exact hS'.closed u hu v (mem_erase.mpr ⟨hvy, hvB⟩) hvS' huv

/-- A connected set is colourable from the lists, or every list is the whole palette. -/
theorem listCol_or_full {B : Finset V} (hc : ConnOn G B) {P : Finset ℕ} {L : V → Finset ℕ}
    (hsub : ∀ v ∈ B, L v ⊆ P) (htight : ∀ v ∈ B, degIn G B v ≤ (L v).card)
    (h2 : ∀ v ∈ B, 2 ≤ (L v).card)
    (hF : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → L u ≠ P → ¬ L v ⊆ L u) :
    ListCol G B L ∨ ∀ v ∈ B, L v = P := by
  by_cases hcol : ListCol G B L
  · exact Or.inl hcol
  right
  by_cases hcut : ∃ w ∈ B, ¬ ConnOn G (B.erase w)
  · obtain ⟨w, hw, hnw⟩ := hcut
    obtain ⟨S, hS⟩ := sep_of_not_conn hnw
    exact absurd (listCol_of_sep hc hsub htight h2 hF S.card w hw S rfl hS) hcol
  push Not at hcut
  intro v hv
  by_contra hne
  have hge : (L v).card ≤ degIn G B v := by
    by_contra hlt
    exact hcol (listCol_of_surplus hc htight hv (by omega))
  have hpos : 0 < degIn G B v := by
    have := h2 v hv
    omega
  obtain ⟨u, hu, hvu⟩ := degIn_pos_iff.mp hpos
  refine hF v hv u hu hvu hne (fun a ha => ?_)
  by_contra ha'
  exact hcol (listCol_of_diff htight hu hv hvu.symm (hcut u hu) ha ha')

/-- **Brooks' theorem with named forbidden colours.**  `P` is a palette of at least three colours.
The list of a vertex in `D` is `P` minus the colour `c v`, the list of any other vertex is `P`;
adjacent vertices of `D` have different colours removed; every list is at least as long as the degree.
Then a connected set `B` is colourable from the lists, or it is a clique on `|P| + 1` vertices all of
whose lists are `P`. -/
theorem named_brooks {B : Finset V} (hc : ConnOn G B) {P : Finset ℕ} (hP : 3 ≤ P.card)
    {D : Finset V} {c : V → ℕ} {L : V → Finset ℕ}
    (hL1 : ∀ v ∈ B, v ∈ D → L v = P.erase (c v)) (hL2 : ∀ v ∈ B, v ∉ D → L v = P)
    (hproper : ∀ u ∈ B, ∀ v ∈ B, u ∈ D → v ∈ D → G.Adj u v → c u ≠ c v)
    (htight : ∀ v ∈ B, degIn G B v ≤ (L v).card) :
    ListCol G B L ∨ (CliqueOn G B ∧ B.card = P.card + 1 ∧ ∀ v ∈ B, L v = P) := by
  have hsub : ∀ v ∈ B, L v ⊆ P := by
    intro v hv a ha
    by_cases hD : v ∈ D
    · rw [hL1 v hv hD] at ha
      exact (mem_erase.mp ha).2
    · rw [hL2 v hv hD] at ha
      exact ha
  have h2 : ∀ v ∈ B, 2 ≤ (L v).card := by
    intro v hv
    by_cases hD : v ∈ D
    · rw [hL1 v hv hD]
      have := pred_card_le_card_erase (s := P) (a := c v)
      omega
    · rw [hL2 v hv hD]
      omega
  have hF : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → L u ≠ P → ¬ L v ⊆ L u := by
    intro u hu v hv huv hne hsubset
    have huD : u ∈ D := by
      by_contra h
      exact hne (hL2 u hu h)
    have hcu : c u ∈ P := by
      by_contra h
      apply hne
      rw [hL1 u hu huD]
      exact erase_eq_of_notMem h
    have hin : c u ∈ L v := by
      by_cases hvD : v ∈ D
      · rw [hL1 v hv hvD]
        exact mem_erase.mpr ⟨hproper u hu v hv huD hvD huv, hcu⟩
      · rw [hL2 v hv hvD]
        exact hcu
    have hout := hsubset hin
    rw [hL1 u hu huD] at hout
    exact (mem_erase.mp hout).1 rfl
  rcases listCol_or_full hc hsub htight h2 hF with h | hall
  · exact Or.inl h
  by_cases hcol : ListCol G B L
  · exact Or.inl hcol
  right
  have hd : ∀ v ∈ B, degIn G B v ≤ P.card := by
    intro v hv
    have := htight v hv
    rw [hall v hv] at this
    exact this
  have hK : CliqueOn G B := by
    by_contra hK
    apply hcol
    by_cases hO : OddCycleOn G B
    · have h3 := hO.2.1
      obtain ⟨v, hv⟩ : B.Nonempty := card_pos.mp (by omega)
      refine listCol_of_surplus hc htight hv ?_
      have := hO.2.2.2 v hv
      rw [hall v hv]
      omega
    · obtain ⟨f, hf1, hf2⟩ := brooks_set hc hd hK hO
      exact ⟨f, fun v hv => by rw [hall v hv]; exact hf1 v hv, hf2⟩
  refine ⟨hK, ?_, hall⟩
  by_cases hB : B.Nonempty
  · obtain ⟨v, hv⟩ := hB
    have h1 := hK.degIn_add_one hv
    have h3 := hd v hv
    have h4 : P.card ≤ degIn G B v := by
      by_contra hlt
      exact hcol (listCol_of_surplus hc htight hv (by rw [hall v hv]; omega))
    omega
  · exfalso
    have hE : ∀ v, v ∉ B := fun v hv => hB ⟨v, hv⟩
    exact hcol ⟨fun _ => 0, fun v hv => absurd hv (hE v), fun u hu => absurd hu (hE u)⟩

end BK9.NamedBrooks
