/-
SCRATCH (not part of the library; compiled by itself, one verdict for the file).

Exchanges in a size-first minimum (3,3,2) partition. The same text as
`bkdb/lean/BK/Exchange.lean` (core Lean, compiled there with a Lean built from
source), here against the pinned toolchain, plus the bridge from mathlib's
`Finite` to the finiteness hypothesis `DFin` at the end.

A partition `Part adj` has parts `P0`, `P1` (3-colourable), `Pb` (bipartite) and one
uncoloured vertex `u`. Sizes are compared by injections: `Emb A B` says that the set `A`
injects into the set `B`, which for finite sets is `|A| ≤ |B|`. `IsMin` is the size-first
minimum: `|Pb|` maximum, then the number of edges inside parts minimum.

Checked here, all without `sorry`:
  * `exch0_isMin`, `exch1_isMin`, `exchb_isMin`: an exchange of the uncoloured vertex `u` with
    a vertex `x` of a part keeps a size-first minimum, when the neighbours of `u` in the part
    are matched injectively with neighbours of `x` and the new part is colourable;
  * `virtual_move0`, `virtual_move1`, `triangle_exch_b`: the virtual move of the history engine;
  * `no_lower0/1/b`: no exchange lowers the number of edges inside parts;
  * `nbr_le_two_0/1`, `nbr_le_one_b`: a neighbour of `u` in a part where `u` has three (two)
    neighbours has at most two (one) neighbours in that part: the first step of Lemma 4(1);
  * `pb_nbrs_two_0/1`: every vertex of a 3-part has two neighbours in `Pb`.

Not checked: Lemma 4 itself (that the neighbours of `u` form a K4 or an odd cycle with it).
-/
import Mathlib.Data.Fintype.Card
import Konigsberg.Areas.Coloring.Basic
import Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas.Proofs

namespace Konigsberg.Scratch.Exchange

open Classical
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

variable {V : Type}

/-- `A` injects into `B` (for finite sets: `|A| ≤ |B|`). -/
def Emb {α : Type} (A B : α → Prop) : Prop :=
  ∃ f : α → α, (∀ a, A a → B (f a)) ∧ (∀ a a', A a → A a' → f a = f a' → a = a')

theorem Emb.refl {α : Type} (A : α → Prop) : Emb A A :=
  ⟨fun a => a, fun _ h => h, fun _ _ _ _ h => h⟩

theorem Emb.trans {α : Type} {A B C : α → Prop} (h1 : Emb A B) (h2 : Emb B C) : Emb A C := by
  obtain ⟨f, hf, hfi⟩ := h1
  obtain ⟨g, hg, hgi⟩ := h2
  refine ⟨fun a => g (f a), fun a ha => hg _ (hf a ha), ?_⟩
  intro a a' ha ha' h
  exact hfi a a' ha ha' (hgi _ _ (hf a ha) (hf a' ha') h)

theorem Emb.congr {α : Type} {A A' B B' : α → Prop} (hA : ∀ a, A' a → A a) (hB : ∀ a, B a → B' a)
    (h : Emb A B) : Emb A' B' := by
  obtain ⟨f, hf, hfi⟩ := h
  exact ⟨f, fun a ha => hB _ (hf a (hA a ha)), fun a a' ha ha' e => hfi a a' (hA a ha) (hA a' ha') e⟩

/-- The ordered pairs that are edges inside `A`. -/
def Ins (adj : V → V → Prop) (A : V → Prop) (e : V × V) : Prop :=
  A e.1 ∧ A e.2 ∧ adj e.1 e.2

/-- The part `A` with `x` taken out and `u` put in. -/
def Sw (A : V → Prop) (u x : V) (z : V) : Prop := (A z ∧ z ≠ x) ∨ z = u

/-- The map on pairs used in `exch_pairs`: an edge at `u` goes to an edge at `x`. -/
noncomputable def exf (u x : V) (g : V → V) (e : V × V) : V × V :=
  if e.1 = u then (x, g e.2) else if e.2 = u then (g e.1, x) else e

theorem exf_fst (u x : V) (g : V → V) (e : V × V) (h : e.1 = u) : exf u x g e = (x, g e.2) := by
  unfold exf
  rw [if_pos h]

theorem exf_snd (u x : V) (g : V → V) (e : V × V) (h1 : e.1 ≠ u) (h2 : e.2 = u) :
    exf u x g e = (g e.1, x) := by
  unfold exf
  rw [if_neg h1, if_pos h2]

theorem exf_none (u x : V) (g : V → V) (e : V × V) (h1 : e.1 ≠ u) (h2 : e.2 ≠ u) :
    exf u x g e = e := by
  unfold exf
  rw [if_neg h1, if_neg h2]

/-- An edge inside the new parts that starts at `u` ends at a neighbour of `u` in `A - x`. -/
theorem sw_F1 (adj : V → V → Prop) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (Other : V × V → Prop) (u x : V)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (e : V × V) (he : Ins adj (Sw A u x) e ∨ Other e) (h1 : e.1 = u) :
    A e.2 ∧ e.2 ≠ x ∧ adj u e.2 := by
  rcases he with he | he
  · obtain ⟨_, hb, hadj⟩ := he
    rw [h1] at hadj
    have hne : e.2 ≠ u := fun h => irrefl u (h ▸ hadj)
    rcases hb with h | h
    · exact ⟨h.1, h.2, hadj⟩
    · exact absurd h hne
  · exact absurd h1 (hOther e he).1

/-- An edge inside the new parts that ends at `u` starts at a neighbour of `u` in `A - x`. -/
theorem sw_F2 (adj : V → V → Prop) (symm : ∀ x y, adj x y → adj y x)
    (A : V → Prop) (Other : V × V → Prop) (u x : V)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (e : V × V) (he : Ins adj (Sw A u x) e ∨ Other e) (h1 : e.1 ≠ u) (h2 : e.2 = u) :
    A e.1 ∧ e.1 ≠ x ∧ adj u e.1 := by
  rcases he with he | he
  · obtain ⟨ha, _, hadj⟩ := he
    rw [h2] at hadj
    rcases ha with h | h
    · exact ⟨h.1, h.2, symm _ _ hadj⟩
    · exact absurd h h1
  · exact absurd h2 (hOther e he).2.1

/-- No edge inside the new parts touches `x`. -/
theorem sw_F3 (adj : V → V → Prop)
    (A : V → Prop) (Other : V × V → Prop) (u x : V) (hu : ¬ A u) (hx : A x)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (e : V × V) (he : Ins adj (Sw A u x) e ∨ Other e) : e.1 ≠ x ∧ e.2 ≠ x := by
  have hux : u ≠ x := fun h => hu (h ▸ hx)
  rcases he with he | he
  · obtain ⟨ha, hb, _⟩ := he
    constructor
    · rcases ha with h | h
      · exact h.2
      · rw [h]
        exact hux
    · rcases hb with h | h
      · exact h.2
      · rw [h]
        exact hux
  · exact ⟨(hOther e he).2.2.1, (hOther e he).2.2.2⟩

/-- **The counting step of an exchange.** `A` is a part, `x ∈ A`, `u ∉ A`; `Other` are the
edges inside the other parts (they avoid `u` and `x`). If `g` matches the neighbours of `u` in
`A - x` injectively with neighbours of `x` in `A`, then `exf u x g` maps the edges inside the
parts after the exchange injectively to the edges inside the parts before it. -/
theorem exf_spec (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (Other : V × V → Prop) (u x : V) (g : V → V)
    (hu : ¬ A u) (hx : A x)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (hg : ∀ z, A z → z ≠ x → adj u z → A (g z) ∧ adj x (g z))
    (hginj : ∀ z z', A z → z ≠ x → adj u z → A z' → z' ≠ x → adj u z' → g z = g z' → z = z') :
    (∀ e, (Ins adj (Sw A u x) e ∨ Other e) →
      (Ins adj A (exf u x g e) ∨ Other (exf u x g e))) ∧
    (∀ e e', (Ins adj (Sw A u x) e ∨ Other e) → (Ins adj (Sw A u x) e' ∨ Other e') →
      exf u x g e = exf u x g e' → e = e') := by
  have F1 := sw_F1 adj irrefl A Other u x hOther
  have F2 := sw_F2 adj symm A Other u x hOther
  have F3 := sw_F3 adj A Other u x hu hx hOther
  refine ⟨?_, ?_⟩
  · -- the image is an edge inside the old parts
    intro e he
    by_cases h1 : e.1 = u
    · obtain ⟨hA2, hne2, hadj2⟩ := F1 e he h1
      rw [exf_fst u x g e h1]
      exact Or.inl ⟨hx, (hg e.2 hA2 hne2 hadj2).1, (hg e.2 hA2 hne2 hadj2).2⟩
    · by_cases h2 : e.2 = u
      · obtain ⟨hA1, hne1, hadj1⟩ := F2 e he h1 h2
        rw [exf_snd u x g e h1 h2]
        exact Or.inl ⟨(hg e.1 hA1 hne1 hadj1).1, hx, symm _ _ (hg e.1 hA1 hne1 hadj1).2⟩
      · rw [exf_none u x g e h1 h2]
        rcases he with he | he
        · obtain ⟨ha, hb, hadj⟩ := he
          have ha' : A e.1 := by
            rcases ha with h | h
            · exact h.1
            · exact absurd h h1
          have hb' : A e.2 := by
            rcases hb with h | h
            · exact h.1
            · exact absurd h h2
          exact Or.inl ⟨ha', hb', hadj⟩
        · exact Or.inr he
  · -- the map is injective on the edges inside the new parts
    intro e e' he he' h
    by_cases h1 : e.1 = u
    · obtain ⟨hA2, hne2, hadj2⟩ := F1 e he h1
      rw [exf_fst u x g e h1] at h
      by_cases h1' : e'.1 = u
      · obtain ⟨hA2', hne2', hadj2'⟩ := F1 e' he' h1'
        rw [exf_fst u x g e' h1'] at h
        have k : g e.2 = g e'.2 := congrArg Prod.snd h
        exact Prod.ext (h1.trans h1'.symm) (hginj e.2 e'.2 hA2 hne2 hadj2 hA2' hne2' hadj2' k)
      · by_cases h2' : e'.2 = u
        · rw [exf_snd u x g e' h1' h2'] at h
          have k : g e.2 = x := congrArg Prod.snd h
          have hxx : adj x (g e.2) := (hg e.2 hA2 hne2 hadj2).2
          rw [k] at hxx
          exact absurd hxx (irrefl x)
        · rw [exf_none u x g e' h1' h2'] at h
          have k : x = e'.1 := congrArg Prod.fst h
          exact absurd k.symm (F3 e' he').1
    · by_cases h2 : e.2 = u
      · obtain ⟨hA1, hne1, hadj1⟩ := F2 e he h1 h2
        rw [exf_snd u x g e h1 h2] at h
        by_cases h1' : e'.1 = u
        · obtain ⟨hA2', hne2', hadj2'⟩ := F1 e' he' h1'
          rw [exf_fst u x g e' h1'] at h
          have k : x = g e'.2 := congrArg Prod.snd h
          have hxx : adj x (g e'.2) := (hg e'.2 hA2' hne2' hadj2').2
          rw [← k] at hxx
          exact absurd hxx (irrefl x)
        · by_cases h2' : e'.2 = u
          · obtain ⟨hA1', hne1', hadj1'⟩ := F2 e' he' h1' h2'
            rw [exf_snd u x g e' h1' h2'] at h
            have k : g e.1 = g e'.1 := congrArg Prod.fst h
            exact Prod.ext (hginj e.1 e'.1 hA1 hne1 hadj1 hA1' hne1' hadj1' k) (h2.trans h2'.symm)
          · rw [exf_none u x g e' h1' h2'] at h
            have k : x = e'.2 := congrArg Prod.snd h
            exact absurd k.symm (F3 e' he').2
      · rw [exf_none u x g e h1 h2] at h
        by_cases h1' : e'.1 = u
        · rw [exf_fst u x g e' h1'] at h
          have k : e.1 = x := congrArg Prod.fst h
          exact absurd k (F3 e he).1
        · by_cases h2' : e'.2 = u
          · rw [exf_snd u x g e' h1' h2'] at h
            have k : e.2 = x := congrArg Prod.snd h
            exact absurd k (F3 e he).2
          · rw [exf_none u x g e' h1' h2'] at h
            exact h

/-- The exchange does not raise the number of edges inside parts. -/
theorem exch_pairs (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (Other : V × V → Prop) (u x : V) (g : V → V)
    (hu : ¬ A u) (hx : A x)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (hg : ∀ z, A z → z ≠ x → adj u z → A (g z) ∧ adj x (g z))
    (hginj : ∀ z z', A z → z ≠ x → adj u z → A z' → z' ≠ x → adj u z' → g z = g z' → z = z') :
    Emb (fun e => Ins adj (Sw A u x) e ∨ Other e) (fun e => Ins adj A e ∨ Other e) :=
  ⟨exf u x g, exf_spec adj symm irrefl A Other u x g hu hx hOther hg hginj⟩

/-- If `x` has a neighbour `w` in `A` that the matching `g` does not use, the edge `(x, w)` is
not in the image of `exf`. -/
theorem exf_miss (adj : V → V → Prop) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (Other : V × V → Prop) (u x : V) (g : V → V)
    (hu : ¬ A u) (hx : A x)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (w : V) (hxw : adj x w)
    (hmiss : ∀ z, A z → z ≠ x → adj u z → g z ≠ w)
    (e : V × V) (he : Ins adj (Sw A u x) e ∨ Other e) : exf u x g e ≠ (x, w) := by
  intro h
  by_cases h1 : e.1 = u
  · obtain ⟨hA2, hne2, hadj2⟩ := sw_F1 adj irrefl A Other u x hOther e he h1
    rw [exf_fst u x g e h1] at h
    exact hmiss e.2 hA2 hne2 hadj2 (congrArg Prod.snd h)
  · by_cases h2 : e.2 = u
    · rw [exf_snd u x g e h1 h2] at h
      have k : x = w := congrArg Prod.snd h
      rw [← k] at hxw
      exact irrefl x hxw
    · rw [exf_none u x g e h1 h2] at h
      exact (sw_F3 adj A Other u x hu hx hOther e he).1 (congrArg Prod.fst h)

/-- Dedekind finiteness: an injective self-map of a subset is onto it. Holds for every finite
type; it is the only form in which finiteness of the graph is used here. -/
def DFin (α : Type) : Prop :=
  ∀ (A : α → Prop) (f : α → α), (∀ a, A a → A (f a)) →
    (∀ a a', A a → A a' → f a = f a' → a = a') → ∀ b, A b → ∃ a, A a ∧ f a = b

/-- **No exchange lowers σ, at the level of pairs.** With the data of `exf_spec` and a
neighbour `w` of `x` in `A` that the matching does not use, the edges inside the old parts do
not inject into the edges inside the new parts. -/
theorem exch_no_lower (adj : V → V → Prop)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (hfin : DFin (V × V))
    (A : V → Prop) (Other : V × V → Prop) (u x : V) (g : V → V)
    (hu : ¬ A u) (hx : A x)
    (hOther : ∀ e, Other e → e.1 ≠ u ∧ e.2 ≠ u ∧ e.1 ≠ x ∧ e.2 ≠ x)
    (hg : ∀ z, A z → z ≠ x → adj u z → A (g z) ∧ adj x (g z))
    (hginj : ∀ z z', A z → z ≠ x → adj u z → A z' → z' ≠ x → adj u z' → g z = g z' → z = z')
    (w : V) (hw : A w) (hxw : adj x w)
    (hmiss : ∀ z, A z → z ≠ x → adj u z → g z ≠ w) :
    ¬ Emb (fun e => Ins adj A e ∨ Other e) (fun e => Ins adj (Sw A u x) e ∨ Other e) := by
  intro hE
  obtain ⟨G, hG, hGi⟩ := hE
  obtain ⟨hmap, hinj⟩ := exf_spec adj symm irrefl A Other u x g hu hx hOther hg hginj
  obtain ⟨a, ha, hfa⟩ := hfin (fun e => Ins adj A e ∨ Other e) (fun e => exf u x g (G e))
    (fun e he => hmap (G e) (hG e he))
    (fun e e' he he' h => hGi e e' he he' (hinj (G e) (G e') (hG e he) (hG e' he') h))
    (x, w) (Or.inl ⟨hx, hw, hxw⟩)
  exact exf_miss adj irrefl A Other u x g hu hx hOther w hxw hmiss (G a) (hG a ha) hfa

/-- The transposition of two vertices. -/
noncomputable def tr (u x z : V) : V := if z = u then x else if z = x then u else z

theorem tr_tr (u x z : V) : tr u x (tr u x z) = z := by
  unfold tr
  by_cases h1 : z = u
  · rw [if_pos h1]
    by_cases h2 : x = u
    · rw [if_pos h2, h1]
      exact h2
    · rw [if_neg h2, if_pos rfl, h1]
  · rw [if_neg h1]
    by_cases h2 : z = x
    · rw [if_pos h2, if_pos rfl, h2]
    · rw [if_neg h2, if_neg h1, if_neg h2]

theorem tr_inj (u x z z' : V) (h : tr u x z = tr u x z') : z = z' := by
  rw [← tr_tr u x z, h, tr_tr]

/-- Exchanging `u` for `x` does not change the size of the part: one direction. -/
theorem sw_emb (A : V → Prop) (u x : V) (hu : ¬ A u) (hx : A x) : Emb (Sw A u x) A := by
  refine ⟨tr u x, ?_, fun z z' _ _ h => tr_inj u x z z' h⟩
  intro z hz
  rcases hz with h | h
  · have h1 : z ≠ u := fun e => hu (e ▸ h.1)
    unfold tr
    rw [if_neg h1, if_neg h.2]
    exact h.1
  · unfold tr
    rw [if_pos h]
    exact hx

/-- The other direction. -/
theorem emb_sw (A : V → Prop) (u x : V) (hu : ¬ A u) : Emb A (Sw A u x) := by
  refine ⟨tr u x, ?_, fun z z' _ _ h => tr_inj u x z z' h⟩
  intro z hz
  have h1 : z ≠ u := fun e => hu (e ▸ hz)
  unfold tr
  rw [if_neg h1]
  by_cases h2 : z = x
  · rw [if_pos h2]
    exact Or.inr rfl
  · rw [if_neg h2]
    exact Or.inl ⟨hz, h2⟩

/-- A (3,3,2) partition of the graph minus the vertex `u`. -/
structure Part (adj : V → V → Prop) where
  u : V
  P0 : V → Prop
  P1 : V → Prop
  Pb : V → Prop
  cover : ∀ z, z = u ∨ P0 z ∨ P1 z ∨ Pb z
  u0 : ¬ P0 u
  u1 : ¬ P1 u
  ub : ¬ Pb u
  d01 : ∀ z, P0 z → ¬ P1 z
  d0b : ∀ z, P0 z → ¬ Pb z
  d1b : ∀ z, P1 z → ¬ Pb z
  col0 : ∃ c : V → Fin 3, ProperOn adj P0 c
  col1 : ∃ c : V → Fin 3, ProperOn adj P1 c
  colb : ∃ c : V → Fin 2, ProperOn adj Pb c

variable {adj : V → V → Prop}

/-- The ordered pairs that are edges inside a part. -/
def Part.In (p : Part adj) (e : V × V) : Prop :=
  Ins adj p.P0 e ∨ Ins adj p.P1 e ∨ Ins adj p.Pb e

/-- Size-first minimum: `|Pb|` maximum, then the number of edges inside parts minimum. -/
def Part.IsMin (p : Part adj) : Prop :=
  ∀ q : Part adj, Emb q.Pb p.Pb ∧ (Emb p.Pb q.Pb → Emb p.In q.In)

/-- A 3-part stays 3-colourable when `u` replaces `x` and has at most two neighbours in the
rest of the part. -/
theorem col_exch3 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (u x a1 a2 : V) (hu : ¬ A u)
    (hcol : ∃ c : V → Fin 3, ProperOn adj A c)
    (hnb : ∀ z, A z → z ≠ x → adj u z → z = a1 ∨ z = a2) :
    ∃ c : V → Fin 3, ProperOn adj (Sw A u x) c := by
  obtain ⟨c, hc⟩ := hcol
  have hc' : ProperOn adj (fun z => A z ∧ z ≠ x) c :=
    fun a b ha hb hab => hc a b ha.1 hb.1 hab
  exact extend_le_two adj symm irrefl (fun z => A z ∧ z ≠ x) c hc' u a1 a2
    (fun h => hu h.1) (fun z hz huz => hnb z hz.1 hz.2 huz)
    (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)

/-- The bipartite part stays bipartite when `u` replaces `x` and has at most one neighbour in
the rest of the part. -/
theorem col_exch2 (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (A : V → Prop) (u x a1 : V)
    (hcol : ∃ c : V → Fin 2, ProperOn adj A c)
    (hnb : ∀ z, A z → z ≠ x → adj u z → z = a1) :
    ∃ c : V → Fin 2, ProperOn adj (Sw A u x) c := by
  obtain ⟨c, hc⟩ := hcol
  have hc' : ProperOn adj (fun z => A z ∧ z ≠ x) c :=
    fun a b ha hb hab => hc a b ha.1 hb.1 hab
  exact extend_le_one adj symm irrefl (fun z => A z ∧ z ≠ x) c hc' u a1
    (fun z hz huz => hnb z hz.1 hz.2 huz) (0 : Fin 2) 1 (by decide)

/-- Exchange `u` with the vertex `x` of `P0`. -/
def Part.exch0 (p : Part adj) (x : V) (hx : p.P0 x)
    (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P0 p.u x) c) : Part adj where
  u := x
  P0 := Sw p.P0 p.u x
  P1 := p.P1
  Pb := p.Pb
  cover := by
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inl (Or.inr h))
    · by_cases hz : z = x
      · exact Or.inl hz
      · exact Or.inr (Or.inl (Or.inl ⟨h, hz⟩))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  u0 := by
    intro h
    rcases h with h | h
    · exact h.2 rfl
    · exact p.u0 (h ▸ hx)
  u1 := p.d01 x hx
  ub := p.d0b x hx
  d01 := by
    intro z h
    rcases h with h | h
    · exact p.d01 z h.1
    · rw [h]
      exact p.u1
  d0b := by
    intro z h
    rcases h with h | h
    · exact p.d0b z h.1
    · rw [h]
      exact p.ub
  d1b := p.d1b
  col0 := hcol
  col1 := p.col1
  colb := p.colb

/-- Exchange `u` with the vertex `x` of `P1`. -/
def Part.exch1 (p : Part adj) (x : V) (hx : p.P1 x)
    (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P1 p.u x) c) : Part adj where
  u := x
  P0 := p.P0
  P1 := Sw p.P1 p.u x
  Pb := p.Pb
  cover := by
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · by_cases hz : z = x
      · exact Or.inl hz
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h, hz⟩)))
    · exact Or.inr (Or.inr (Or.inr h))
  u0 := fun h => p.d01 x h hx
  u1 := by
    intro h
    rcases h with h | h
    · exact h.2 rfl
    · exact p.u1 (h ▸ hx)
  ub := p.d1b x hx
  d01 := by
    intro z h0 h
    rcases h with h | h
    · exact p.d01 z h0 h.1
    · exact p.u0 (h ▸ h0)
  d0b := p.d0b
  d1b := by
    intro z h
    rcases h with h | h
    · exact p.d1b z h.1
    · rw [h]
      exact p.ub
  col0 := p.col0
  col1 := hcol
  colb := p.colb

/-- Exchange `u` with the vertex `x` of `Pb`. -/
def Part.exchb (p : Part adj) (x : V) (hx : p.Pb x)
    (hcol : ∃ c : V → Fin 2, ProperOn adj (Sw p.Pb p.u x) c) : Part adj where
  u := x
  P0 := p.P0
  P1 := p.P1
  Pb := Sw p.Pb p.u x
  cover := by
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · by_cases hz : z = x
      · exact Or.inl hz
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hz⟩)))
  u0 := fun h => p.d0b x h hx
  u1 := fun h => p.d1b x h hx
  ub := by
    intro h
    rcases h with h | h
    · exact h.2 rfl
    · exact p.ub (h ▸ hx)
  d01 := p.d01
  d0b := by
    intro z h0 h
    rcases h with h | h
    · exact p.d0b z h0 h.1
    · exact p.u0 (h ▸ h0)
  d1b := by
    intro z h1 h
    rcases h with h | h
    · exact p.d1b z h1 h.1
    · exact p.u1 (h ▸ h1)
  col0 := p.col0
  col1 := p.col1
  colb := hcol

/-- An exchange in `P0` keeps a size-first minimum. -/
theorem exch0_isMin (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (x : V) (hx : p.P0 x) (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P0 p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.P0 z → z ≠ x → adj p.u z → p.P0 (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.P0 z → z ≠ x → adj p.u z → p.P0 z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z') :
    (p.exch0 x hx hcol).IsMin := by
  have hemb : Emb (p.exch0 x hx hcol).In p.In := by
    refine exch_pairs adj symm irrefl p.P0 (fun e => Ins adj p.P1 e ∨ Ins adj p.Pb e)
      p.u x g p.u0 hx ?_ hg hginj
    intro e he
    rcases he with he | he
    · exact ⟨fun h => p.u1 (h ▸ he.1), fun h => p.u1 (h ▸ he.2.1),
        fun h => p.d01 x hx (h ▸ he.1), fun h => p.d01 x hx (h ▸ he.2.1)⟩
    · exact ⟨fun h => p.ub (h ▸ he.1), fun h => p.ub (h ▸ he.2.1),
        fun h => p.d0b x hx (h ▸ he.1), fun h => p.d0b x hx (h ▸ he.2.1)⟩
  intro r
  obtain ⟨h1, h2⟩ := hmin r
  exact ⟨h1, fun h => Emb.trans hemb (h2 h)⟩

/-- An exchange in `P1` keeps a size-first minimum. -/
theorem exch1_isMin (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (x : V) (hx : p.P1 x) (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P1 p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.P1 z → z ≠ x → adj p.u z → p.P1 (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.P1 z → z ≠ x → adj p.u z → p.P1 z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z') :
    (p.exch1 x hx hcol).IsMin := by
  have hemb : Emb (p.exch1 x hx hcol).In p.In := by
    have h := exch_pairs adj symm irrefl p.P1 (fun e => Ins adj p.P0 e ∨ Ins adj p.Pb e)
      p.u x g p.u1 hx (by
        intro e he
        rcases he with he | he
        · exact ⟨fun h => p.u0 (h ▸ he.1), fun h => p.u0 (h ▸ he.2.1),
            fun h => p.d01 x (h ▸ he.1) hx, fun h => p.d01 x (h ▸ he.2.1) hx⟩
        · exact ⟨fun h => p.ub (h ▸ he.1), fun h => p.ub (h ▸ he.2.1),
            fun h => p.d1b x hx (h ▸ he.1), fun h => p.d1b x hx (h ▸ he.2.1)⟩) hg hginj
    refine Emb.congr ?_ ?_ h
    · intro e he
      rcases he with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr he)
    · intro e he
      rcases he with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr he)
  intro r
  obtain ⟨h1, h2⟩ := hmin r
  exact ⟨h1, fun h => Emb.trans hemb (h2 h)⟩

/-- An exchange in `Pb` keeps a size-first minimum (`|Pb|` does not change). -/
theorem exchb_isMin (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (x : V) (hx : p.Pb x) (hcol : ∃ c : V → Fin 2, ProperOn adj (Sw p.Pb p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.Pb z → z ≠ x → adj p.u z → p.Pb (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.Pb z → z ≠ x → adj p.u z → p.Pb z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z') :
    (p.exchb x hx hcol).IsMin := by
  have hemb : Emb (p.exchb x hx hcol).In p.In := by
    have h := exch_pairs adj symm irrefl p.Pb (fun e => Ins adj p.P0 e ∨ Ins adj p.P1 e)
      p.u x g p.ub hx (by
        intro e he
        rcases he with he | he
        · exact ⟨fun h => p.u0 (h ▸ he.1), fun h => p.u0 (h ▸ he.2.1),
            fun h => p.d0b x (h ▸ he.1) hx, fun h => p.d0b x (h ▸ he.2.1) hx⟩
        · exact ⟨fun h => p.u1 (h ▸ he.1), fun h => p.u1 (h ▸ he.2.1),
            fun h => p.d1b x (h ▸ he.1) hx, fun h => p.d1b x (h ▸ he.2.1) hx⟩) hg hginj
    refine Emb.congr ?_ ?_ h
    · intro e he
      rcases he with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr he)
      · exact Or.inl he
    · intro e he
      rcases he with he | he | he
      · exact Or.inr (Or.inr he)
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
  have hsz2 : Emb p.Pb (p.exchb x hx hcol).Pb := emb_sw p.Pb p.u x p.ub
  intro r
  obtain ⟨h1, h2⟩ := hmin r
  exact ⟨Emb.trans h1 hsz2, fun h => Emb.trans hemb (h2 (Emb.trans hsz2 h))⟩

/-- **Virtual move, in `P0`.** In a size-first minimum partition let the uncoloured vertex `u`
have exactly the neighbours `x1, x2, x3` in `P0`, with `x1 ~ x2` and `x1 ~ x3`. Then there is a
size-first minimum partition with `x1` uncoloured, `u` in `P0` in its place, and `P1`, `Pb`
unchanged. -/
theorem virtual_move0 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (x1 x2 x3 : V) (hx1 : p.P0 x1)
    (hu : ∀ z, p.P0 z → adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (h12 : adj x1 x2) (h13 : adj x1 x3) :
    ∃ q : Part adj, q.IsMin ∧ q.u = x1 ∧ q.P0 = Sw p.P0 p.u x1 ∧ q.P1 = p.P1 ∧ q.Pb = p.Pb := by
  have hnb : ∀ z, p.P0 z → z ≠ x1 → adj p.u z → z = x2 ∨ z = x3 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have hsub : ∀ z, p.P0 z → z ≠ x1 → adj p.u z → p.P0 z ∧ adj x1 z := by
    intro z hz hne huz
    refine ⟨hz, ?_⟩
    rcases hnb z hz hne huz with h | h
    · rw [h]
      exact h12
    · rw [h]
      exact h13
  have hcol := col_exch3 symm irrefl p.P0 p.u x1 x2 x3 p.u0 p.col0 hnb
  exact ⟨p.exch0 x1 hx1 hcol,
    exch0_isMin p hmin symm irrefl x1 hx1 hcol (fun z => z) hsub
      (fun _ _ _ _ _ _ _ _ h => h), rfl, rfl, rfl, rfl⟩

/-- **Virtual move, in `P1`.** -/
theorem virtual_move1 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (x1 x2 x3 : V) (hx1 : p.P1 x1)
    (hu : ∀ z, p.P1 z → adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (h12 : adj x1 x2) (h13 : adj x1 x3) :
    ∃ q : Part adj, q.IsMin ∧ q.u = x1 ∧ q.P0 = p.P0 ∧ q.P1 = Sw p.P1 p.u x1 ∧ q.Pb = p.Pb := by
  have hnb : ∀ z, p.P1 z → z ≠ x1 → adj p.u z → z = x2 ∨ z = x3 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have hsub : ∀ z, p.P1 z → z ≠ x1 → adj p.u z → p.P1 z ∧ adj x1 z := by
    intro z hz hne huz
    refine ⟨hz, ?_⟩
    rcases hnb z hz hne huz with h | h
    · rw [h]
      exact h12
    · rw [h]
      exact h13
  have hcol := col_exch3 symm irrefl p.P1 p.u x1 x2 x3 p.u1 p.col1 hnb
  exact ⟨p.exch1 x1 hx1 hcol,
    exch1_isMin p hmin symm irrefl x1 hx1 hcol (fun z => z) hsub
      (fun _ _ _ _ _ _ _ _ h => h), rfl, rfl, rfl, rfl⟩

/-- **Triangle exchange in the bipartite part.** `u` has exactly the neighbours `y1, y2` in
`Pb`, and `y1 ~ y2`. Taking `y1` out and putting `u` in gives a size-first minimum partition
with `y1` uncoloured. -/
theorem triangle_exch_b (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x)
    (y1 y2 : V) (hy1 : p.Pb y1)
    (hu : ∀ z, p.Pb z → adj p.u z → z = y1 ∨ z = y2)
    (h12 : adj y1 y2) :
    ∃ q : Part adj, q.IsMin ∧ q.u = y1 ∧ q.P0 = p.P0 ∧ q.P1 = p.P1 ∧ q.Pb = Sw p.Pb p.u y1 := by
  have hnb : ∀ z, p.Pb z → z ≠ y1 → adj p.u z → z = y2 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h
    · exact absurd h hne
    · exact h
  have hsub : ∀ z, p.Pb z → z ≠ y1 → adj p.u z → p.Pb z ∧ adj y1 z := by
    intro z hz hne huz
    refine ⟨hz, ?_⟩
    rw [hnb z hz hne huz]
    exact h12
  have hcol := col_exch2 symm irrefl p.Pb p.u y1 y2 p.colb hnb
  exact ⟨p.exchb y1 hy1 hcol,
    exchb_isMin p hmin symm irrefl y1 hy1 hcol (fun z => z) hsub
      (fun _ _ _ _ _ _ _ _ h => h), rfl, rfl, rfl, rfl⟩

/-! ### Consequences of minimality (finiteness enters through `DFin`) -/

theorem other0 (p : Part adj) (x : V) (hx : p.P0 x) (e : V × V)
    (he : Ins adj p.P1 e ∨ Ins adj p.Pb e) : e.1 ≠ p.u ∧ e.2 ≠ p.u ∧ e.1 ≠ x ∧ e.2 ≠ x := by
  rcases he with he | he
  · exact ⟨fun h => p.u1 (h ▸ he.1), fun h => p.u1 (h ▸ he.2.1),
      fun h => p.d01 x hx (h ▸ he.1), fun h => p.d01 x hx (h ▸ he.2.1)⟩
  · exact ⟨fun h => p.ub (h ▸ he.1), fun h => p.ub (h ▸ he.2.1),
      fun h => p.d0b x hx (h ▸ he.1), fun h => p.d0b x hx (h ▸ he.2.1)⟩

theorem other1 (p : Part adj) (x : V) (hx : p.P1 x) (e : V × V)
    (he : Ins adj p.P0 e ∨ Ins adj p.Pb e) : e.1 ≠ p.u ∧ e.2 ≠ p.u ∧ e.1 ≠ x ∧ e.2 ≠ x := by
  rcases he with he | he
  · exact ⟨fun h => p.u0 (h ▸ he.1), fun h => p.u0 (h ▸ he.2.1),
      fun h => p.d01 x (h ▸ he.1) hx, fun h => p.d01 x (h ▸ he.2.1) hx⟩
  · exact ⟨fun h => p.ub (h ▸ he.1), fun h => p.ub (h ▸ he.2.1),
      fun h => p.d1b x hx (h ▸ he.1), fun h => p.d1b x hx (h ▸ he.2.1)⟩

theorem otherb (p : Part adj) (x : V) (hx : p.Pb x) (e : V × V)
    (he : Ins adj p.P0 e ∨ Ins adj p.P1 e) : e.1 ≠ p.u ∧ e.2 ≠ p.u ∧ e.1 ≠ x ∧ e.2 ≠ x := by
  rcases he with he | he
  · exact ⟨fun h => p.u0 (h ▸ he.1), fun h => p.u0 (h ▸ he.2.1),
      fun h => p.d0b x (h ▸ he.1) hx, fun h => p.d0b x (h ▸ he.2.1) hx⟩
  · exact ⟨fun h => p.u1 (h ▸ he.1), fun h => p.u1 (h ▸ he.2.1),
      fun h => p.d1b x (h ▸ he.1) hx, fun h => p.d1b x (h ▸ he.2.1) hx⟩

/-- **No σ-lowering exchange in `P0`.** In a size-first minimum partition, if the neighbours of
`u` in `P0 - x` are matched injectively with neighbours of `x` in `P0` and the exchanged part
is colourable, then `x` has no further neighbour `w` in `P0`. -/
theorem no_lower0 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (x : V) (hx : p.P0 x) (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P0 p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.P0 z → z ≠ x → adj p.u z → p.P0 (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.P0 z → z ≠ x → adj p.u z → p.P0 z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z')
    (w : V) (hw : p.P0 w) (hxw : adj x w)
    (hmiss : ∀ z, p.P0 z → z ≠ x → adj p.u z → g z ≠ w) : False := by
  have h : Emb p.In (p.exch0 x hx hcol).In := (hmin (p.exch0 x hx hcol)).2 (Emb.refl _)
  exact exch_no_lower adj symm irrefl hfin p.P0 (fun e => Ins adj p.P1 e ∨ Ins adj p.Pb e)
    p.u x g p.u0 hx (other0 p x hx) hg hginj w hw hxw hmiss h

/-- **No σ-lowering exchange in `P1`.** -/
theorem no_lower1 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (x : V) (hx : p.P1 x) (hcol : ∃ c : V → Fin 3, ProperOn adj (Sw p.P1 p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.P1 z → z ≠ x → adj p.u z → p.P1 (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.P1 z → z ≠ x → adj p.u z → p.P1 z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z')
    (w : V) (hw : p.P1 w) (hxw : adj x w)
    (hmiss : ∀ z, p.P1 z → z ≠ x → adj p.u z → g z ≠ w) : False := by
  have h : Emb p.In (p.exch1 x hx hcol).In := (hmin (p.exch1 x hx hcol)).2 (Emb.refl _)
  refine exch_no_lower adj symm irrefl hfin p.P1 (fun e => Ins adj p.P0 e ∨ Ins adj p.Pb e)
    p.u x g p.u1 hx (other1 p x hx) hg hginj w hw hxw hmiss (Emb.congr ?_ ?_ h)
  · intro e he
    rcases he with he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inl he
    · exact Or.inr (Or.inr he)
  · intro e he
    rcases he with he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inl he
    · exact Or.inr (Or.inr he)

/-- **No σ-lowering exchange in `Pb`.** -/
theorem no_lowerb (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (x : V) (hx : p.Pb x) (hcol : ∃ c : V → Fin 2, ProperOn adj (Sw p.Pb p.u x) c)
    (g : V → V)
    (hg : ∀ z, p.Pb z → z ≠ x → adj p.u z → p.Pb (g z) ∧ adj x (g z))
    (hginj : ∀ z z', p.Pb z → z ≠ x → adj p.u z → p.Pb z' → z' ≠ x → adj p.u z' →
      g z = g z' → z = z')
    (w : V) (hw : p.Pb w) (hxw : adj x w)
    (hmiss : ∀ z, p.Pb z → z ≠ x → adj p.u z → g z ≠ w) : False := by
  have h : Emb p.In (p.exchb x hx hcol).In :=
    (hmin (p.exchb x hx hcol)).2 (emb_sw p.Pb p.u x p.ub)
  refine exch_no_lower adj symm irrefl hfin p.Pb (fun e => Ins adj p.P0 e ∨ Ins adj p.P1 e)
    p.u x g p.ub hx (otherb p x hx) hg hginj w hw hxw hmiss (Emb.congr ?_ ?_ h)
  · intro e he
    rcases he with he | he | he
    · exact Or.inr (Or.inr he)
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · intro e he
    rcases he with he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
    · exact Or.inl he

/-- `b1` at `x2`, `b2` elsewhere. -/
noncomputable def pick2 (x2 b1 b2 z : V) : V := if z = x2 then b1 else b2

theorem pick2_pos (x2 b1 b2 z : V) (h : z = x2) : pick2 x2 b1 b2 z = b1 := by
  unfold pick2
  rw [if_pos h]

theorem pick2_neg (x2 b1 b2 z : V) (h : z ≠ x2) : pick2 x2 b1 b2 z = b2 := by
  unfold pick2
  rw [if_neg h]

/-- **Degree bound next to `u`, in `P0`** (the first step of Lemma 4(1)). In a size-first
minimum partition let `u` have no neighbours in `P0` other than `x1, x2, x3`. Then `x1` does
not have three distinct neighbours in `P0`. -/
theorem nbr_le_two_0 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (x1 x2 x3 : V) (hx1 : p.P0 x1)
    (hu : ∀ z, p.P0 z → adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (b1 b2 b3 : V) (hb1 : p.P0 b1) (hb2 : p.P0 b2) (hb3 : p.P0 b3)
    (a1 : adj x1 b1) (a2 : adj x1 b2) (a3 : adj x1 b3)
    (d12 : b1 ≠ b2) (d13 : b1 ≠ b3) (d23 : b2 ≠ b3) : False := by
  have hnb : ∀ z, p.P0 z → z ≠ x1 → adj p.u z → z = x2 ∨ z = x3 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have hcol := col_exch3 symm irrefl p.P0 p.u x1 x2 x3 p.u0 p.col0 hnb
  refine no_lower0 p hmin symm irrefl hfin x1 hx1 hcol (pick2 x2 b1 b2) ?_ ?_ b3 hb3 a3 ?_
  · intro z _ _ _
    by_cases hz : z = x2
    · rw [pick2_pos x2 b1 b2 z hz]
      exact ⟨hb1, a1⟩
    · rw [pick2_neg x2 b1 b2 z hz]
      exact ⟨hb2, a2⟩
  · intro z z' hz hne huz hz' hne' huz' h
    by_cases k : z = x2
    · by_cases k' : z' = x2
      · exact k.trans k'.symm
      · rw [pick2_pos x2 b1 b2 z k, pick2_neg x2 b1 b2 z' k'] at h
        exact absurd h d12
    · by_cases k' : z' = x2
      · rw [pick2_neg x2 b1 b2 z k, pick2_pos x2 b1 b2 z' k'] at h
        exact absurd h.symm d12
      · rcases hnb z hz hne huz with e | e
        · exact absurd e k
        · rcases hnb z' hz' hne' huz' with e' | e'
          · exact absurd e' k'
          · exact e.trans e'.symm
  · intro z _ _ _
    by_cases hz : z = x2
    · rw [pick2_pos x2 b1 b2 z hz]
      exact d13
    · rw [pick2_neg x2 b1 b2 z hz]
      exact d23

/-- **Degree bound next to `u`, in `P1`.** -/
theorem nbr_le_two_1 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (x1 x2 x3 : V) (hx1 : p.P1 x1)
    (hu : ∀ z, p.P1 z → adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (b1 b2 b3 : V) (hb1 : p.P1 b1) (hb2 : p.P1 b2) (hb3 : p.P1 b3)
    (a1 : adj x1 b1) (a2 : adj x1 b2) (a3 : adj x1 b3)
    (d12 : b1 ≠ b2) (d13 : b1 ≠ b3) (d23 : b2 ≠ b3) : False := by
  have hnb : ∀ z, p.P1 z → z ≠ x1 → adj p.u z → z = x2 ∨ z = x3 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  have hcol := col_exch3 symm irrefl p.P1 p.u x1 x2 x3 p.u1 p.col1 hnb
  refine no_lower1 p hmin symm irrefl hfin x1 hx1 hcol (pick2 x2 b1 b2) ?_ ?_ b3 hb3 a3 ?_
  · intro z _ _ _
    by_cases hz : z = x2
    · rw [pick2_pos x2 b1 b2 z hz]
      exact ⟨hb1, a1⟩
    · rw [pick2_neg x2 b1 b2 z hz]
      exact ⟨hb2, a2⟩
  · intro z z' hz hne huz hz' hne' huz' h
    by_cases k : z = x2
    · by_cases k' : z' = x2
      · exact k.trans k'.symm
      · rw [pick2_pos x2 b1 b2 z k, pick2_neg x2 b1 b2 z' k'] at h
        exact absurd h d12
    · by_cases k' : z' = x2
      · rw [pick2_neg x2 b1 b2 z k, pick2_pos x2 b1 b2 z' k'] at h
        exact absurd h.symm d12
      · rcases hnb z hz hne huz with e | e
        · exact absurd e k
        · rcases hnb z' hz' hne' huz' with e' | e'
          · exact absurd e' k'
          · exact e.trans e'.symm
  · intro z _ _ _
    by_cases hz : z = x2
    · rw [pick2_pos x2 b1 b2 z hz]
      exact d13
    · rw [pick2_neg x2 b1 b2 z hz]
      exact d23

/-- **Degree bound next to `u`, in `Pb`.** In a size-first minimum partition let `u` have no
neighbours in `Pb` other than `y1, y2`. Then `y1` does not have two distinct neighbours in
`Pb`. -/
theorem nbr_le_one_b (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin (V × V))
    (y1 y2 : V) (hy1 : p.Pb y1)
    (hu : ∀ z, p.Pb z → adj p.u z → z = y1 ∨ z = y2)
    (b1 b2 : V) (hb1 : p.Pb b1) (hb2 : p.Pb b2)
    (a1 : adj y1 b1) (a2 : adj y1 b2) (d12 : b1 ≠ b2) : False := by
  have hnb : ∀ z, p.Pb z → z ≠ y1 → adj p.u z → z = y2 := by
    intro z hz hne huz
    rcases hu z hz huz with h | h
    · exact absurd h hne
    · exact h
  have hcol := col_exch2 symm irrefl p.Pb p.u y1 y2 p.colb hnb
  refine no_lowerb p hmin symm irrefl hfin y1 hy1 hcol (fun _ => b1) ?_ ?_ b2 hb2 a2 ?_
  · intro z _ _ _
    exact ⟨hb1, a1⟩
  · intro z z' hz hne huz hz' hne' huz' _
    exact (hnb z hz hne huz).trans (hnb z' hz' hne' huz').symm
  · intro z _ _ _
    exact d12

/-- **Every vertex of `P0` has two neighbours in `Pb`.** In a size-first minimum partition a
vertex `y` of `P0` with at most one neighbour in `Pb` could be moved to `Pb`, which would make
`Pb` larger. -/
theorem pb_nbrs_two_0 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin V)
    (y a1 : V) (hy : p.P0 y) (hnb : ∀ z, p.Pb z → adj y z → z = a1) : False := by
  have hcolb : ∃ c : V → Fin 2, ProperOn adj (fun z => p.Pb z ∨ z = y) c := by
    obtain ⟨c, hc⟩ := p.colb
    exact extend_le_one adj symm irrefl p.Pb c hc y a1 hnb (0 : Fin 2) 1 (by decide)
  have hcol0 : ∃ c : V → Fin 3, ProperOn adj (fun z => p.P0 z ∧ z ≠ y) c := by
    obtain ⟨c, hc⟩ := p.col0
    exact ⟨c, fun a b ha hb hab => hc a b ha.1 hb.1 hab⟩
  let r : Part adj :=
    { u := p.u
      P0 := fun z => p.P0 z ∧ z ≠ y
      P1 := p.P1
      Pb := fun z => p.Pb z ∨ z = y
      cover := by
        intro z
        rcases p.cover z with h | h | h | h
        · exact Or.inl h
        · by_cases hz : z = y
          · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
          · exact Or.inr (Or.inl ⟨h, hz⟩)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      u0 := fun h => p.u0 h.1
      u1 := p.u1
      ub := by
        intro h
        rcases h with h | h
        · exact p.ub h
        · exact p.u0 (h ▸ hy)
      d01 := fun z h => p.d01 z h.1
      d0b := by
        intro z h hb
        rcases hb with hb | hb
        · exact p.d0b z h.1 hb
        · exact h.2 hb
      d1b := by
        intro z h hb
        rcases hb with hb | hb
        · exact p.d1b z h hb
        · exact p.d01 y hy (hb ▸ h)
      col0 := hcol0
      col1 := p.col1
      colb := hcolb }
  obtain ⟨f, hf, hfi⟩ := (hmin r).1
  obtain ⟨a, ha, hfa⟩ := hfin (fun z => p.Pb z ∨ z = y) f
    (fun a ha => Or.inl (hf a ha)) hfi y (Or.inr rfl)
  have : p.Pb y := hfa ▸ hf a ha
  exact p.d0b y hy this

/-- **Every vertex of `P1` has two neighbours in `Pb`.** -/
theorem pb_nbrs_two_1 (p : Part adj) (hmin : p.IsMin)
    (symm : ∀ x y, adj x y → adj y x) (irrefl : ∀ x, ¬ adj x x) (hfin : DFin V)
    (y a1 : V) (hy : p.P1 y) (hnb : ∀ z, p.Pb z → adj y z → z = a1) : False := by
  have hcolb : ∃ c : V → Fin 2, ProperOn adj (fun z => p.Pb z ∨ z = y) c := by
    obtain ⟨c, hc⟩ := p.colb
    exact extend_le_one adj symm irrefl p.Pb c hc y a1 hnb (0 : Fin 2) 1 (by decide)
  have hcol1 : ∃ c : V → Fin 3, ProperOn adj (fun z => p.P1 z ∧ z ≠ y) c := by
    obtain ⟨c, hc⟩ := p.col1
    exact ⟨c, fun a b ha hb hab => hc a b ha.1 hb.1 hab⟩
  let r : Part adj :=
    { u := p.u
      P0 := p.P0
      P1 := fun z => p.P1 z ∧ z ≠ y
      Pb := fun z => p.Pb z ∨ z = y
      cover := by
        intro z
        rcases p.cover z with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · by_cases hz : z = y
          · exact Or.inr (Or.inr (Or.inr (Or.inr hz)))
          · exact Or.inr (Or.inr (Or.inl ⟨h, hz⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      u0 := p.u0
      u1 := fun h => p.u1 h.1
      ub := by
        intro h
        rcases h with h | h
        · exact p.ub h
        · exact p.u1 (h ▸ hy)
      d01 := fun z h h1 => p.d01 z h h1.1
      d0b := by
        intro z h hb
        rcases hb with hb | hb
        · exact p.d0b z h hb
        · exact p.d01 y (hb ▸ h) hy
      d1b := by
        intro z h hb
        rcases hb with hb | hb
        · exact p.d1b z h.1 hb
        · exact h.2 hb
      col0 := p.col0
      col1 := hcol1
      colb := hcolb }
  obtain ⟨f, hf, hfi⟩ := (hmin r).1
  obtain ⟨a, ha, hfa⟩ := hfin (fun z => p.Pb z ∨ z = y) f
    (fun a ha => Or.inl (hf a ha)) hfi y (Or.inr rfl)
  have : p.Pb y := hfa ▸ hf a ha
  exact p.d1b y hy this

/-! ### Bridge to mathlib -/

/-- Every finite type is Dedekind finite in the sense of `DFin`. -/
theorem dfin_of_finite (α : Type) [Finite α] : DFin α := by
  intro A f hmaps hinj b hb
  have hF : Function.Injective
      (fun a : {a : α // A a} => (⟨f a.1, hmaps a.1 a.2⟩ : {a : α // A a})) := by
    intro a a' h
    exact Subtype.ext (hinj a.1 a'.1 a.2 a'.2 (congrArg Subtype.val h))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hF ⟨b, hb⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

/-- For a finite `SimpleGraph`: in a size-first minimum partition no vertex of `P0` has all
its neighbours in `Pb` equal to one vertex. -/
theorem simpleGraph_pb_nbrs_two_0 {V : Type} [Finite V] (G : SimpleGraph V)
    (p : Part G.Adj) (hmin : p.IsMin) (y a1 : V) (hy : p.P0 y)
    (hnb : ∀ z, p.Pb z → G.Adj y z → z = a1) : False :=
  pb_nbrs_two_0 p hmin (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x)
    (dfin_of_finite V) y a1 hy hnb

/-- For a finite `SimpleGraph`: in a size-first minimum partition, if the uncoloured vertex
has no neighbours in `P0` other than `x1, x2, x3`, then `x1` does not have three distinct
neighbours in `P0`. -/
theorem simpleGraph_nbr_le_two_0 {V : Type} [Finite V] (G : SimpleGraph V)
    (p : Part G.Adj) (hmin : p.IsMin) (x1 x2 x3 : V) (hx1 : p.P0 x1)
    (hu : ∀ z, p.P0 z → G.Adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (b1 b2 b3 : V) (hb1 : p.P0 b1) (hb2 : p.P0 b2) (hb3 : p.P0 b3)
    (a1 : G.Adj x1 b1) (a2 : G.Adj x1 b2) (a3 : G.Adj x1 b3)
    (d12 : b1 ≠ b2) (d13 : b1 ≠ b3) (d23 : b2 ≠ b3) : False :=
  nbr_le_two_0 p hmin (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x)
    (dfin_of_finite (V × V)) x1 x2 x3 hx1 hu b1 b2 b3 hb1 hb2 hb3 a1 a2 a3 d12 d13 d23

end Konigsberg.Scratch.Exchange
