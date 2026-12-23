import Mathlib

/-!
# Independent transversals when every vertex has at most two conflicts

`independent_transversal`: let `R` be a symmetric irreflexive relation on a finite type in which every
element is related to at most two others, and let the elements be divided into parts.  If each part in
a family has at least 8 elements of a set `S`, one can choose one element of `S` from each of these
parts so that no two chosen elements are related.

The proof avoids Haxell's theorem.  The pairs of `R` are split into three matchings (greedily: a pair
meets at most two others).  For one matching, `halve` keeps at least half of every part, rounded down,
with no matched pair inside: pair up the elements of each part and choose one from each pair, following
the matching.  Three halvings take 8 to 1.
-/

namespace BK9.Transversal

open Finset

/-- A matching, as a relation. -/
structure IsMatching {α : Type} (M : α → α → Prop) : Prop where
  symm : ∀ u v, M u v → M v u
  irrefl : ∀ u, ¬ M u u
  unique : ∀ u v w, M u v → M u w → v = w

section Halve

variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

/-- Halving with one element excluded. -/
theorem halve_aux (M : α → α → Prop) (hM : IsMatching M) (part : α → ι) :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n → ∀ y ∈ S,
      ∃ S' : Finset α, S' ⊆ S.erase y ∧ (∀ u ∈ S', ∀ v ∈ S', ¬ M u v) ∧
        ∀ i : ι, (S.filter (fun x => part x = i)).card ≤
          2 * (S'.filter (fun x => part x = i)).card + 1 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS y hy
    by_cases hA : ∃ y' ∈ S, y' ≠ y ∧ part y' = part y
    · obtain ⟨y', hy'S, hne, hpart⟩ := hA
      have hy'1 : y' ∈ S.erase y := mem_erase.mpr ⟨hne, hy'S⟩
      have hc1 : (S.erase y).card = S.card - 1 := card_erase_of_mem hy
      have hc2 : ((S.erase y).erase y').card = (S.erase y).card - 1 := card_erase_of_mem hy'1
      have hpos : 0 < (S.erase y).card := card_pos.mpr ⟨y', hy'1⟩
      have hlt : ((S.erase y).erase y').card < n := by omega
      have hy'2 : y' ∉ (S.erase y).erase y' := notMem_erase y' _
      have key : ∃ S'' : Finset α, S'' ⊆ (S.erase y).erase y' ∧
          (∀ u ∈ S'', ∀ v ∈ S'', ¬ M u v) ∧ (∀ u ∈ S'', ¬ M y' u) ∧
          ∀ i : ι, (((S.erase y).erase y').filter (fun x => part x = i)).card ≤
            2 * (S''.filter (fun x => part x = i)).card + 1 := by
        by_cases hz : ∃ z ∈ (S.erase y).erase y', M y' z
        · obtain ⟨z, hzS, hMz⟩ := hz
          obtain ⟨S'', hsub, hind, hcnt⟩ := ih _ hlt _ rfl z hzS
          refine ⟨S'', hsub.trans (erase_subset _ _), hind, ?_, hcnt⟩
          intro u hu hMu
          have hzu : z = u := hM.unique y' z u hMz hMu
          exact (mem_erase.mp (hsub hu)).1 hzu.symm
        · by_cases hne2 : ((S.erase y).erase y').Nonempty
          · obtain ⟨w, hw⟩ := hne2
            obtain ⟨S'', hsub, hind, hcnt⟩ := ih _ hlt _ rfl w hw
            refine ⟨S'', hsub.trans (erase_subset _ _), hind, ?_, hcnt⟩
            intro u hu hMu
            exact hz ⟨u, (hsub.trans (erase_subset _ _)) hu, hMu⟩
          · refine ⟨∅, empty_subset _, ?_, ?_, ?_⟩
            · intro u hu
              exact absurd hu (notMem_empty u)
            · intro u hu
              exact absurd hu (notMem_empty u)
            · intro i
              have hem : (S.erase y).erase y' = ∅ := not_nonempty_iff_eq_empty.mp hne2
              rw [hem]
              simp
      obtain ⟨S'', hsub, hind, hfree, hcnt⟩ := key
      have hy'S'' : y' ∉ S'' := fun h => hy'2 (hsub h)
      refine ⟨insert y' S'', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with h | h
        · rw [h]
          exact hy'1
        · exact erase_subset _ _ (hsub h)
      · intro u hu v hv
        rcases mem_insert.mp hu with h1 | h1
        · rcases mem_insert.mp hv with h2 | h2
          · rw [h1, h2]
            exact hM.irrefl y'
          · rw [h1]
            exact hfree v h2
        · rcases mem_insert.mp hv with h2 | h2
          · rw [h2]
            exact fun h => hfree u h1 (hM.symm u y' h)
          · exact hind u h1 v h2
      · intro i
        have hc := hcnt i
        by_cases hi : part y = i
        · have h1 : (S.filter (fun x => part x = i)).card ≤
              (((S.erase y).erase y').filter (fun x => part x = i)).card + 2 := by
            have hsubset : S.filter (fun x => part x = i) ⊆
                insert y (insert y' (((S.erase y).erase y').filter (fun x => part x = i))) := by
              intro x hx
              obtain ⟨hxS, hxp⟩ := mem_filter.mp hx
              by_cases hxy : x = y
              · rw [hxy]
                exact mem_insert_self _ _
              · by_cases hxy' : x = y'
                · rw [hxy']
                  exact mem_insert_of_mem (mem_insert_self _ _)
                · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
                    ⟨mem_erase.mpr ⟨hxy', mem_erase.mpr ⟨hxy, hxS⟩⟩, hxp⟩))
            have h0 := card_le_card hsubset
            have h2 := card_insert_le y
              (insert y' (((S.erase y).erase y').filter (fun x => part x = i)))
            have h3 := card_insert_le y' (((S.erase y).erase y').filter (fun x => part x = i))
            omega
          have h2 : ((insert y' S'').filter (fun x => part x = i)).card =
              (S''.filter (fun x => part x = i)).card + 1 := by
            have hp : part y' = i := hpart.trans hi
            rw [filter_insert, if_pos hp, card_insert_of_notMem]
            intro h
            exact hy'S'' (mem_filter.mp h).1
          omega
        · have h1 : (S.filter (fun x => part x = i)).card ≤
              (((S.erase y).erase y').filter (fun x => part x = i)).card := by
            apply card_le_card
            intro x hx
            obtain ⟨hxS, hxp⟩ := mem_filter.mp hx
            have hxy : x ≠ y := fun h => hi (by rw [← h]; exact hxp)
            have hxy' : x ≠ y' := fun h => hi (by rw [← hpart, ← h]; exact hxp)
            exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxy', mem_erase.mpr ⟨hxy, hxS⟩⟩, hxp⟩
          have h2 : (S''.filter (fun x => part x = i)).card ≤
              ((insert y' S'').filter (fun x => part x = i)).card :=
            card_le_card (filter_subset_filter _ (subset_insert _ _))
          omega
    · have hc1 : (S.erase y).card = S.card - 1 := card_erase_of_mem hy
      have hpos : 0 < S.card := card_pos.mpr ⟨y, hy⟩
      have hlt : (S.erase y).card < n := by omega
      have hQ : ∀ i, part y = i → (S.filter (fun x => part x = i)).card ≤ 1 := by
        intro i hi
        have hsub : S.filter (fun x => part x = i) ⊆ {y} := by
          intro x hx
          obtain ⟨hxS, hxp⟩ := mem_filter.mp hx
          by_contra hxy
          exact hA ⟨x, hxS, fun h => hxy (mem_singleton.mpr h), hxp.trans hi.symm⟩
        simpa using card_le_card hsub
      have key : ∃ S'' : Finset α, S'' ⊆ S.erase y ∧ (∀ u ∈ S'', ∀ v ∈ S'', ¬ M u v) ∧
          ∀ i : ι, ((S.erase y).filter (fun x => part x = i)).card ≤
            2 * (S''.filter (fun x => part x = i)).card + 1 := by
        by_cases hne : (S.erase y).Nonempty
        · obtain ⟨w, hw⟩ := hne
          obtain ⟨S'', hsub, hind, hcnt⟩ := ih _ hlt _ rfl w hw
          exact ⟨S'', hsub.trans (erase_subset _ _), hind, hcnt⟩
        · refine ⟨∅, empty_subset _, ?_, ?_⟩
          · intro u hu
            exact absurd hu (notMem_empty u)
          · intro i
            have hem : S.erase y = ∅ := not_nonempty_iff_eq_empty.mp hne
            rw [hem]
            simp
      obtain ⟨S'', hsub, hind, hcnt⟩ := key
      refine ⟨S'', hsub, hind, ?_⟩
      intro i
      by_cases hi : part y = i
      · have h1 := hQ i hi
        omega
      · have h1 : (S.filter (fun x => part x = i)).card ≤
            ((S.erase y).filter (fun x => part x = i)).card := by
          apply card_le_card
          intro x hx
          obtain ⟨hxS, hxp⟩ := mem_filter.mp hx
          exact mem_filter.mpr
            ⟨mem_erase.mpr ⟨fun h => hi (by rw [← h]; exact hxp), hxS⟩, hxp⟩
        have h2 := hcnt i
        omega

/-- For a matching `M`, every finite set has a subset without matched pairs that keeps at least
half of each part, rounded down. -/
theorem halve (M : α → α → Prop) (hM : IsMatching M) (part : α → ι) (S : Finset α) :
    ∃ S' : Finset α, S' ⊆ S ∧ (∀ u ∈ S', ∀ v ∈ S', ¬ M u v) ∧
      ∀ i : ι, (S.filter (fun x => part x = i)).card ≤
        2 * (S'.filter (fun x => part x = i)).card + 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    obtain ⟨S', hsub, hind, hcnt⟩ := halve_aux M hM part S.card S rfl y hy
    exact ⟨S', hsub.trans (erase_subset _ _), hind, hcnt⟩
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · intro u hu
      exact absurd hu (notMem_empty u)
    · intro i
      have hem : S = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [hem]
      simp

/-- Three matchings and parts of size at least 8. -/
theorem transversal_of_matchings (M1 M2 M3 : α → α → Prop) (h1 : IsMatching M1)
    (h2 : IsMatching M2) (h3 : IsMatching M3) (part : α → ι) (S : Finset α) (I : Finset ι)
    (hbig : ∀ i ∈ I, 8 ≤ (S.filter (fun x => part x = i)).card) :
    ∃ f : {i // i ∈ I} → α, (∀ i, f i ∈ S ∧ part (f i) = i.1) ∧
      ∀ i j, ¬ M1 (f i) (f j) ∧ ¬ M2 (f i) (f j) ∧ ¬ M3 (f i) (f j) := by
  obtain ⟨S1, s1, i1, c1⟩ := halve M1 h1 part S
  obtain ⟨S2, s2, i2, c2⟩ := halve M2 h2 part S1
  obtain ⟨S3, s3, i3, c3⟩ := halve M3 h3 part S2
  have hex : ∀ i : {i // i ∈ I}, ∃ x, x ∈ S3 ∧ part x = i.1 := by
    intro i
    have a := hbig i.1 i.2
    have b := c1 i.1
    have c := c2 i.1
    have d := c3 i.1
    have hpos : 0 < (S3.filter (fun x => part x = i.1)).card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  choose f hf using hex
  refine ⟨f, fun i => ⟨s1 (s2 (s3 (hf i).1)), (hf i).2⟩, fun i j => ⟨?_, ?_, ?_⟩⟩
  · exact i1 _ (s2 (s3 (hf i).1)) _ (s2 (s3 (hf j).1))
  · exact i2 _ (s3 (hf i).1) _ (s3 (hf j).1)
  · exact i3 _ (hf i).1 _ (hf j).1

end Halve

/-- A set of pairs in which every element lies in at most two pairs can be coloured with three
colours so that pairs sharing an element get different colours. -/
theorem edge_color {α : Type} (E : Finset (Sym2 α))
    (hdeg : ∀ v : α, ∀ T : Finset (Sym2 α), T ⊆ E → (∀ e ∈ T, v ∈ e) → T.card ≤ 2) :
    ∃ c : Sym2 α → Fin 3, ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ v, v ∈ e → v ∈ f → c e ≠ c f := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun e he => absurd he (notMem_empty e)⟩
  | insert e E he ih =>
    obtain ⟨c, hc⟩ := ih (fun v T hT hv => hdeg v T (hT.trans (subset_insert _ _)) hv)
    have hA : ((E.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).image c).card ≤ 2 := by
      refine le_trans card_image_le ?_
      revert he hdeg
      refine Sym2.inductionOn e (fun a b => ?_)
      intro he hdeg
      have ha : (E.filter (fun f => a ∈ f)).card ≤ 1 := by
        have h := hdeg a (insert s(a, b) (E.filter (fun f => a ∈ f))) ?_ ?_
        · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)] at h
          omega
        · exact insert_subset_insert _ (filter_subset _ _)
        · intro f hf
          rcases mem_insert.mp hf with h | h
          · rw [h]
            exact Sym2.mem_mk_left a b
          · exact (mem_filter.mp h).2
      have hb : (E.filter (fun f => b ∈ f)).card ≤ 1 := by
        have h := hdeg b (insert s(a, b) (E.filter (fun f => b ∈ f))) ?_ ?_
        · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)] at h
          omega
        · exact insert_subset_insert _ (filter_subset _ _)
        · intro f hf
          rcases mem_insert.mp hf with h | h
          · rw [h]
            exact Sym2.mem_mk_right a b
          · exact (mem_filter.mp h).2
      have hsub : E.filter (fun f => ∃ v, v ∈ s(a, b) ∧ v ∈ f) ⊆
          E.filter (fun f => a ∈ f) ∪ E.filter (fun f => b ∈ f) := by
        intro f hf
        obtain ⟨hfE, v, hv, hvf⟩ := mem_filter.mp hf
        rcases Sym2.mem_iff.mp hv with h | h
        · exact mem_union_left _ (mem_filter.mpr ⟨hfE, h ▸ hvf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hfE, h ▸ hvf⟩)
      have h1 := card_le_card hsub
      have h2 := card_union_le (E.filter (fun f => a ∈ f)) (E.filter (fun f => b ∈ f))
      omega
    obtain ⟨col, -, hcol⟩ := exists_mem_notMem_of_card_lt_card
      (show ((E.filter (fun f => ∃ v, v ∈ e ∧ v ∈ f)).image c).card <
          (univ : Finset (Fin 3)).card by
        rw [card_univ, Fintype.card_fin]
        omega)
    refine ⟨Function.update c e col, ?_⟩
    intro e1 h1 e2 h2 hne v hv1 hv2
    rcases mem_insert.mp h1 with r1 | r1
    · rcases mem_insert.mp h2 with r2 | r2
      · exact absurd (r1.trans r2.symm) hne
      · have hne2 : e2 ≠ e := fun h => he (h ▸ r2)
        rw [r1, Function.update_self, Function.update_of_ne hne2]
        intro h
        exact hcol (mem_image.mpr ⟨e2, mem_filter.mpr ⟨r2, v, r1 ▸ hv1, hv2⟩, h.symm⟩)
    · have hne1 : e1 ≠ e := fun h => he (h ▸ r1)
      rcases mem_insert.mp h2 with r2 | r2
      · rw [r2, Function.update_self, Function.update_of_ne hne1]
        intro h
        exact hcol (mem_image.mpr ⟨e1, mem_filter.mpr ⟨r1, v, r2 ▸ hv2, hv1⟩, h⟩)
      · have hne2 : e2 ≠ e := fun h => he (h ▸ r2)
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hc e1 r1 e2 r2 hne v hv1 hv2

/-- A symmetric irreflexive relation in which every element has at most two partners is the
union of three matchings. -/
theorem three_matchings {α : Type} [Fintype α] (R : α → α → Prop) (hs : ∀ u v, R u v → R v u)
    (hi : ∀ u, ¬ R u u) (hdeg : ∀ u : α, ∀ T : Finset α, (∀ v ∈ T, R u v) → T.card ≤ 2) :
    ∃ M : Fin 3 → α → α → Prop, (∀ j, IsMatching (M j)) ∧ ∀ u v, R u v → ∃ j, M j u v := by
  classical
  let E : Finset (Sym2 α) := univ.filter (fun e => ∃ u v, e = s(u, v) ∧ R u v)
  have hE : ∀ u v, s(u, v) ∈ E ↔ R u v := by
    intro u v
    constructor
    · intro h
      obtain ⟨-, a, b, hab, hR⟩ := mem_filter.mp h
      rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact hR
      · rw [h1, h2]
        exact hs _ _ hR
    · intro h
      exact mem_filter.mpr ⟨mem_univ _, u, v, rfl, h⟩
  have hdegE : ∀ v : α, ∀ T : Finset (Sym2 α), T ⊆ E → (∀ e ∈ T, v ∈ e) → T.card ≤ 2 := by
    intro v T hT hv
    have hsub : T ⊆ (univ.filter (fun w => R v w)).image (fun w => s(v, w)) := by
      intro e he
      obtain ⟨w, hw⟩ : ∃ w, e = s(v, w) := hv e he
      have hmem : s(v, w) ∈ E := hw ▸ hT he
      rw [hw]
      exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, (hE v w).mp hmem⟩, rfl⟩
    refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
    exact hdeg v _ (fun w hw => (mem_filter.mp hw).2)
  obtain ⟨c, hc⟩ := edge_color E hdegE
  refine ⟨fun j u v => R u v ∧ c s(u, v) = j, ?_, fun u v h => ⟨c s(u, v), h, rfl⟩⟩
  intro j
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    refine ⟨hs u v h.1, ?_⟩
    rw [Sym2.eq_swap]
    exact h.2
  · intro u h
    exact hi u h.1
  · intro u v w h1 h2
    by_contra hne
    have hne' : s(u, v) ≠ s(u, w) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h''⟩
      · exact hne h'
      · have h3 := h1.1
        rw [h''] at h3
        exact hi u h3
    exact hc _ ((hE u v).mpr h1.1) _ ((hE u w).mpr h2.1) hne' u (Sym2.mem_mk_left u v)
      (Sym2.mem_mk_left u w) (h1.2.trans h2.2.symm)

/-- The independent transversal theorem in the form needed for the hitting lemma. -/
theorem independent_transversal {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (R : α → α → Prop) (hs : ∀ u v, R u v → R v u) (hi : ∀ u, ¬ R u u)
    (hdeg : ∀ u : α, ∀ T : Finset α, (∀ v ∈ T, R u v) → T.card ≤ 2)
    (part : α → ι) (S : Finset α) (I : Finset ι)
    (hbig : ∀ i ∈ I, 8 ≤ (S.filter (fun x => part x = i)).card) :
    ∃ f : {i // i ∈ I} → α, (∀ i, f i ∈ S ∧ part (f i) = i.1) ∧ ∀ i j, ¬ R (f i) (f j) := by
  obtain ⟨M, hM, hcov⟩ := three_matchings R hs hi hdeg
  obtain ⟨f, hf, hind⟩ :=
    transversal_of_matchings (M 0) (M 1) (M 2) (hM 0) (hM 1) (hM 2) part S I hbig
  refine ⟨f, hf, fun i j hR => ?_⟩
  obtain ⟨k, hk⟩ := hcov _ _ hR
  obtain ⟨h0, h1, h2⟩ := hind i j
  fin_cases k
  · exact h0 hk
  · exact h1 hk
  · exact h2 hk

end BK9.Transversal
