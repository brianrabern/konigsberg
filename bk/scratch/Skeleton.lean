/-
THE SKELETON.  The main line of the proof of K6 at Δ = 9, top down.

SCRATCH COPY of bkdb `lean/BK/Skeleton.lean` with `lean/BK/Partition.lean` inlined (bkdb is the
master; `sh lean/skeleton.sh` there lists the lemmas that are still `sorry`).  **This file contains
`sorry`.**  Here `too_long` uses mathlib.  The theorem `k6_at_nine` at the end
is proved from them; when the list is empty the theorem is proved.  In words: `lean/PROOF.md`.

The proof in one paragraph.  Take a critical counterexample.  Split its vertices but one into two
3-colourable parts and a bipartite part, optimally (the bipartite part as large as possible, then
as few edges inside parts as possible); put the vertex left out in a part where it just fails to
fit.  A *walk* is a sequence of such optimal partitions in which, at each step, one vertex of the
component of the left-out vertex takes its place and moves to another part, by fixed rules, each
vertex at most once.  Four lemmas: a walk of length 0 exists (`partition`); every partition of a
walk has the local structure of Lemma 4 (`structure_lemma`); a vertex of the active component that
has not moved can move, and the result is again a walk (`shuffle`); the active component always has
such a vertex (`supply`).  So there are walks of every length.  But each vertex moves at most
once (`too_long`).

    k6_at_nine
    ├── critical           a counterexample gives a critical one                       PROVED
    ├── walks              walks of every length                                       proved from:
    │   ├── partition      an optimal partition exists: a walk of length 0             PROVED
    │   └── step           a walk can be made one move longer                          proved from:
    │       ├── structure_lemma   Lemma 4 for every partition of a walk                sorry
    │       ├── supply     the active component has a vertex that has not moved        proved from:
    │       │   ├── no_exhaust_three   the active component is a K4 of a 3-part        sorry
    │       │   ├── no_exhaust_edge    it is a triangle of the bipartite part          sorry
    │       │   └── no_exhaust_path    it is a longer odd cycle                        sorry
    │       └── shuffle    a walk and one more legal move give a longer walk           proved from:
    │           ├── Walk.extend   bookkeeping                                          PROVED
    │           └── move_exists   the rules name a move; optimality is kept            sorry
    └── too_long           a walk is no longer than the number of vertices             PROVED

Two kinds of object.  A `Walk` is bare: where each vertex is at each time, which vertex moves,
that every partition is optimal, and that the rules are followed.  Nothing about K4s, cycles or
degrees is part of it.  A `Hist` (`History.lean`) is the decorated sequence that the exhaustion
lemmas work in: it carries Lemma 4 as fields.  `structure_lemma` is the only bridge from the first
to the second, so Lemma 4 is proved once and `partition` and `shuffle` do not carry it.

The rules speak about one step (`StepOK`): the parts, the left-out vertex, the vertices that may
still move, the vertex that moves and where it goes.  They are the rule set of
`docs/LEMMA9_AUDIT.md` §5 and `research/swap/hist/CANONICAL.md` §14: S3F; the order of targets in
the bipartite part (an entry that does not exhaust before one that does; a K2 component before a
long path); canonical exit; rule C′.  These statements have not been tested against a formal
proof of the lemmas that use them.
-/

import Mathlib.Data.Fintype.Card
import Konigsberg.Areas.Coloring.Mozhan.Proofs

namespace Konigsberg.Areas.Coloring.Mozhan

open Classical
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

/-! ### The target statement (core form, as in bkdb `lean/BK/K6Statement.lean`) -/

/-- A finite simple graph on the vertex set `Fin n`. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ x y, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- Every vertex has at most `d` neighbours. -/
def Graph.MaxDegLE {n : Nat} (G : Graph n) (d : Nat) : Prop :=
  ∀ v, ∃ l : List (Fin n), l.length ≤ d ∧ ∀ w, G.adj v w → w ∈ l

/-- `G` has a proper colouring with `k` colours. -/
def Graph.Colourable {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, ∀ x y, G.adj x y → c x ≠ c y

/-- `G` contains a clique on `k` vertices. -/
def Graph.HasClique {n : Nat} (G : Graph n) (k : Nat) : Prop :=
  ∃ l : List (Fin n), l.length = k ∧ l.Nodup ∧ ∀ x, x ∈ l → ∀ y, y ∈ l → x ≠ y → G.adj x y

/-- **Target of the K6 programme (milestone M2).**  A graph with maximum degree at most 9 that is not
8-colourable contains a K6.  (For maximum degree at most 8 this is Brooks' theorem; the content is
chromatic number = maximum degree = 9.)  NOT PROVED. -/
def K6Statement : Prop :=
  ∀ (n : Nat) (G : Graph n), G.MaxDegLE 9 → ¬ G.Colourable 8 → G.HasClique 6


/-! ## Copy of bkdb `lean/BK/Partition.lean` (no `sorry`) -/

/-! ### Finiteness -/

/-- A list without repetition that contains every element of the type. -/
structure Enum (α : Type) where
  all : List α
  nodup : all.Nodup
  mem : ∀ a, a ∈ all

/-- The number of elements that satisfy `A`. -/
noncomputable def Enum.cnt {α : Type} (E : Enum α) (A : α → Prop) : Nat :=
  (E.all.filter (fun a => decide (A a))).length

theorem length_le_of_nodup_subset {α : Type} :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ a, a ∈ l1 → a ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l1, l2, hnd, hsub => by
    have ha : a ∈ l2 := hsub a (by simp)
    have hnd' := List.nodup_cons.mp hnd
    have ih := length_le_of_nodup_subset l1 (l2.erase a) hnd'.2 (by
      intro x hx
      have hxa : x ≠ a := fun e => hnd'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).mpr (hsub x (List.mem_cons_of_mem _ hx)))
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < l2.length := List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
    simp only [List.length_cons]
    omega

/-- A list without repetition inside a list that is no longer contains all of it. -/
theorem subset_of_nodup_length {α : Type} (l1 l2 : List α) (hnd : l1.Nodup)
    (hsub : ∀ a, a ∈ l1 → a ∈ l2) (hlen : l2.length ≤ l1.length) : ∀ b, b ∈ l2 → b ∈ l1 := by
  intro b hb
  apply Classical.byContradiction
  intro hnb
  have h := length_le_of_nodup_subset l1 (l2.erase b) hnd (by
    intro x hx
    have hxb : x ≠ b := fun e => hnb (e ▸ hx)
    exact (List.mem_erase_of_ne hxb).mpr (hsub x hx))
  have hl := List.length_erase_of_mem hb
  have hpos : 0 < l2.length := List.length_pos_iff_exists_mem.mpr ⟨b, hb⟩
  omega

theorem emb_of_lists {α : Type} : ∀ (la lb : List α), la.Nodup → lb.Nodup →
    la.length ≤ lb.length →
    ∃ f : α → α, (∀ a, a ∈ la → f a ∈ lb) ∧ (∀ a a', a ∈ la → a' ∈ la → f a = f a' → a = a')
  | [], _, _, _, _ =>
    ⟨fun a => a, fun a h => absurd h (by simp), fun a _ h => absurd h (by simp)⟩
  | _ :: _, [], _, _, h => absurd h (by simp)
  | a :: la, b :: lb, hna, hnb, h => by
    have hna' := List.nodup_cons.mp hna
    have hnb' := List.nodup_cons.mp hnb
    obtain ⟨f, hf, hinj⟩ := emb_of_lists la lb hna'.2 hnb'.2 (by simpa using h)
    have key : ∀ z, z ∈ a :: la → z ≠ a → z ∈ la := by
      intro z hz hza
      rcases List.mem_cons.mp hz with e | e
      · exact absurd e hza
      · exact e
    refine ⟨fun x => if x = a then b else f x, ?_, ?_⟩
    · intro x hx
      show (if x = a then b else f x) ∈ b :: lb
      by_cases hxa : x = a
      · rw [if_pos hxa]
        simp
      · rw [if_neg hxa]
        exact List.mem_cons_of_mem _ (hf x (key x hx hxa))
    · intro x y hx hy hxy
      have hxy' : (if x = a then b else f x) = (if y = a then b else f y) := hxy
      by_cases hxa : x = a
      · by_cases hya : y = a
        · rw [hxa, hya]
        · rw [if_pos hxa, if_neg hya] at hxy'
          exact absurd (hxy' ▸ hf y (key y hy hya)) hnb'.1
      · by_cases hya : y = a
        · rw [if_neg hxa, if_pos hya] at hxy'
          exact absurd (hxy' ▸ hf x (key x hx hxa)) hnb'.1
        · rw [if_neg hxa, if_neg hya] at hxy'
          exact hinj x y (key x hx hxa) (key y hy hya) hxy'

theorem Enum.mem_filter {α : Type} (E : Enum α) (A : α → Prop) (a : α) :
    a ∈ E.all.filter (fun a => decide (A a)) ↔ A a := by
  rw [List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro h
    exact ⟨E.mem a, decide_eq_true h⟩

theorem Enum.nodup_filter {α : Type} (E : Enum α) (A : α → Prop) :
    (E.all.filter (fun a => decide (A a))).Nodup :=
  List.Nodup.sublist List.filter_sublist E.nodup

/-- `|A| ≤ |B|` gives an injection of `A` into `B`. -/
theorem Enum.emb_of_cnt_le {α : Type} (E : Enum α) (A B : α → Prop) (h : E.cnt A ≤ E.cnt B) :
    Emb A B := by
  obtain ⟨f, hf, hinj⟩ := emb_of_lists _ _ (E.nodup_filter A) (E.nodup_filter B) h
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    exact (E.mem_filter B _).mp (hf a ((E.mem_filter A a).mpr ha))
  · intro a a' ha ha' e
    exact hinj a a' ((E.mem_filter A a).mpr ha) ((E.mem_filter A a').mpr ha') e

theorem nodup_map_on {α : Type} (f : α → α) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ a a', a ∈ l → a' ∈ l → f a = f a' → a = a') : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ hnd
  intro a b ha hb hab h
  exact hab (hinj a b ha hb h)

/-- An injection of `A` into `B` gives `|A| ≤ |B|`. -/
theorem Enum.cnt_le_of_emb {α : Type} (E : Enum α) (A B : α → Prop) (h : Emb A B) :
    E.cnt A ≤ E.cnt B := by
  obtain ⟨f, hf, hinj⟩ := h
  have hnd := nodup_map_on f _ (E.nodup_filter A) (fun a a' ha ha' e =>
    hinj a a' ((E.mem_filter A a).mp ha) ((E.mem_filter A a').mp ha') e)
  have hsub : ∀ x, x ∈ (E.all.filter (fun a => decide (A a))).map f →
      x ∈ E.all.filter (fun a => decide (B a)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (E.mem_filter B _).mpr (hf a ((E.mem_filter A a).mp ha))
  have hle := length_le_of_nodup_subset _ _ hnd hsub
  rw [List.length_map] at hle
  exact hle

/-- An enumerated type is Dedekind finite. -/
theorem Enum.dfin {α : Type} (E : Enum α) : DFin α := by
  intro A f hf hinj b hb
  have hnd := nodup_map_on f _ (E.nodup_filter A) (fun a a' ha ha' e =>
    hinj a a' ((E.mem_filter A a).mp ha) ((E.mem_filter A a').mp ha') e)
  have hsub : ∀ x, x ∈ (E.all.filter (fun a => decide (A a))).map f →
      x ∈ E.all.filter (fun a => decide (A a)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact (E.mem_filter A _).mpr (hf a ((E.mem_filter A a).mp ha))
  have hall := subset_of_nodup_length _ _ hnd hsub (by rw [List.length_map]; exact Nat.le_refl _)
    b ((E.mem_filter A b).mpr hb)
  obtain ⟨a, ha, e⟩ := List.mem_map.mp hall
  exact ⟨a, (E.mem_filter A a).mp ha, e⟩

/-- The vertices `0, …, n − 1`. -/
def enumFin (n : Nat) : Enum (Fin n) where
  all := List.finRange n
  nodup := List.nodup_finRange n
  mem := List.mem_finRange

/-- Pairs. -/
def Enum.prod {α β : Type} (E : Enum α) (F : Enum β) : Enum (α × β) where
  all := E.all.flatMap (fun a => F.all.map (fun b => (a, b)))
  nodup := by
    rw [List.Nodup, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (congrArg Prod.snd e)) F.nodup
    · refine List.Pairwise.imp ?_ E.nodup
      intro a1 a2 hne x hx y hy e
      obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b2, _, rfl⟩ := List.mem_map.mp hy
      exact hne (congrArg Prod.fst e)
  mem := by
    intro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, E.mem a, List.mem_map.mpr ⟨b, F.mem b, rfl⟩⟩

/-! ### A minimum exists -/

theorem exists_max (p : Nat → Prop) :
    ∀ b, (∀ k, p k → k ≤ b) → (∃ k, p k) → ∃ k, p k ∧ ∀ j, p j → j ≤ k := by
  intro b
  induction b with
  | zero =>
    intro hb ⟨k, hk⟩
    exact ⟨k, hk, fun j hj => by have := hb j hj; have := hb k hk; omega⟩
  | succ b ih =>
    intro hb hex
    by_cases hp : p (b + 1)
    · exact ⟨b + 1, hp, hb⟩
    · refine ih ?_ hex
      intro k hk
      have h1 := hb k hk
      have h2 : k ≠ b + 1 := fun e => hp (e ▸ hk)
      omega

theorem exists_min (p : Nat → Prop) (h : ∃ k, p k) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  have key : ∀ b, (∃ k, k ≤ b ∧ p k) → ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
    intro b
    induction b with
    | zero =>
      intro ⟨k, hk0, hk⟩
      have : k = 0 := by omega
      subst this
      exact ⟨0, hk, fun j _ => Nat.zero_le j⟩
    | succ b ih =>
      intro ⟨k, hkb, hk⟩
      by_cases hex : ∃ k, k ≤ b ∧ p k
      · exact ih hex
      · have hk1 : k = b + 1 := by
          apply Classical.byContradiction
          intro hne
          exact hex ⟨k, by omega, hk⟩
        subst hk1
        refine ⟨b + 1, hk, ?_⟩
        intro j hj
        apply Classical.byContradiction
        intro hlt
        exact hex ⟨j, by omega, hj⟩
  obtain ⟨k, hk⟩ := h
  exact key k ⟨k, Nat.le_refl k, hk⟩

variable {V : Type} {adj : V → V → Prop}

/-- **A size-first minimum exists**: among all partitions take `|Pb|` maximum, and among those
the number of edges inside parts minimum. -/
theorem exists_isMin (EV : Enum V) (EE : Enum (V × V)) (p0 : Part adj) :
    ∃ p : Part adj, p.IsMin := by
  obtain ⟨k, ⟨p1, hp1⟩, hk⟩ := exists_max (fun k => ∃ p : Part adj, EV.cnt p.Pb = k)
    EV.all.length
    (by
      intro k ⟨p, hp⟩
      rw [← hp]
      exact List.length_filter_le _ _)
    ⟨_, p0, rfl⟩
  obtain ⟨m, ⟨p, hpk, hpm⟩, hm⟩ := exists_min
    (fun m => ∃ p : Part adj, EV.cnt p.Pb = k ∧ EE.cnt p.In = m) ⟨_, p1, hp1, rfl⟩
  refine ⟨p, fun q => ⟨?_, ?_⟩⟩
  · apply EV.emb_of_cnt_le
    rw [hpk]
    exact hk _ ⟨q, rfl⟩
  · intro he
    have h1 := EV.cnt_le_of_emb _ _ he
    have h2 := hk _ ⟨q, rfl⟩
    have hq : EV.cnt q.Pb = k := by omega
    apply EE.emb_of_cnt_le
    rw [hpm]
    exact hm _ ⟨q, hq, rfl⟩

/-! ### The first partition, and gluing colourings -/

/-- An 8-colouring of the graph without the edges at `v` is a (3,3,2) partition with `v` left
out: colours 0, 1, 2; colours 3, 4, 5; colours 6, 7. -/
def partOfColouring {n : Nat} (G : Graph n) (v : Fin n) (c : Fin n → Fin 8)
    (hc : ∀ x y, G.adj x y → x ≠ v → y ≠ v → c x ≠ c y) : Part G.adj where
  u := v
  P0 := fun z => z ≠ v ∧ (c z).val < 3
  P1 := fun z => z ≠ v ∧ 3 ≤ (c z).val ∧ (c z).val < 6
  Pb := fun z => z ≠ v ∧ 6 ≤ (c z).val
  cover := by
    intro z
    by_cases h : z = v
    · exact Or.inl h
    · by_cases h3 : (c z).val < 3
      · exact Or.inr (Or.inl ⟨h, h3⟩)
      · by_cases h6 : (c z).val < 6
        · exact Or.inr (Or.inr (Or.inl ⟨h, by omega, h6⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))
  u0 := fun h => h.1 rfl
  u1 := fun h => h.1 rfl
  ub := fun h => h.1 rfl
  d01 := fun z h0 h1 => by
    have := h0.2
    have := h1.2.1
    omega
  d0b := fun z h0 hb => by
    have := h0.2
    have := hb.2
    omega
  d1b := fun z h1 hb => by
    have := h1.2.2
    have := hb.2
    omega
  col0 := ⟨fun z => ⟨(c z).val % 3, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 3 = (c y).val % 3 := congrArg Fin.val e
    have := hx.2
    have := hy.2
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩
  col1 := ⟨fun z => ⟨(c z).val % 3, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 3 = (c y).val % 3 := congrArg Fin.val e
    have := hx.2.1
    have := hx.2.2
    have := hy.2.1
    have := hy.2.2
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩
  colb := ⟨fun z => ⟨(c z).val % 2, Nat.mod_lt _ (by decide)⟩, by
    intro x y hx hy hxy e
    have e' : (c x).val % 2 = (c y).val % 2 := congrArg Fin.val e
    have := hx.2
    have := hy.2
    have := (c x).isLt
    have := (c y).isLt
    exact hc x y hxy hx.1 hy.1 (Fin.ext (by omega))⟩

/-- The colour of `z` when three colourings are put side by side. -/
noncomputable def glueVal {W : Type} (A0 A1 : W → Prop) (c0 c1 : W → Fin 3) (cb : W → Fin 2)
    (z : W) : Nat :=
  if A0 z then (c0 z).val else if A1 z then 3 + (c1 z).val else 6 + (cb z).val

theorem glueVal_cases {W : Type} (A0 A1 Ab : W → Prop) (c0 c1 : W → Fin 3) (cb : W → Fin 2)
    (z : W) (hcov : A0 z ∨ A1 z ∨ Ab z) :
    (A0 z ∧ glueVal A0 A1 c0 c1 cb z = (c0 z).val) ∨
    (A1 z ∧ glueVal A0 A1 c0 c1 cb z = 3 + (c1 z).val) ∨
    (Ab z ∧ glueVal A0 A1 c0 c1 cb z = 6 + (cb z).val) := by
  unfold glueVal
  by_cases h0 : A0 z
  · rw [if_pos h0]
    exact Or.inl ⟨h0, rfl⟩
  · rw [if_neg h0]
    by_cases h1 : A1 z
    · rw [if_pos h1]
      exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · rw [if_neg h1]
      rcases hcov with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact Or.inr (Or.inr ⟨h, rfl⟩)

/-- Three properly coloured sets, with 3, 3 and 2 colours, that cover the graph give an
8-colouring. -/
theorem glue8 {n : Nat} (G : Graph n) (A0 A1 Ab : Fin n → Prop) (hcov : ∀ z, A0 z ∨ A1 z ∨ Ab z)
    (h0 : ∃ c : Fin n → Fin 3, ProperOn G.adj A0 c)
    (h1 : ∃ c : Fin n → Fin 3, ProperOn G.adj A1 c)
    (hb : ∃ c : Fin n → Fin 2, ProperOn G.adj Ab c) : G.Colourable 8 := by
  obtain ⟨c0, hc0⟩ := h0
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨cb, hcb⟩ := hb
  have hlt : ∀ z, glueVal A0 A1 c0 c1 cb z < 8 := by
    intro z
    have := (c0 z).isLt
    have := (c1 z).isLt
    have := (cb z).isLt
    rcases glueVal_cases A0 A1 Ab c0 c1 cb z (hcov z) with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> omega
  refine ⟨fun z => ⟨glueVal A0 A1 c0 c1 cb z, hlt z⟩, ?_⟩
  intro x y hxy e
  have e' : glueVal A0 A1 c0 c1 cb x = glueVal A0 A1 c0 c1 cb y := congrArg Fin.val e
  have := (c0 x).isLt
  have := (c1 x).isLt
  have := (cb x).isLt
  have := (c0 y).isLt
  have := (c1 y).isLt
  have := (cb y).isLt
  rcases glueVal_cases A0 A1 Ab c0 c1 cb x (hcov x) with ⟨hx, ex⟩ | ⟨hx, ex⟩ | ⟨hx, ex⟩ <;>
    rcases glueVal_cases A0 A1 Ab c0 c1 cb y (hcov y) with ⟨hy, ey⟩ | ⟨hy, ey⟩ | ⟨hy, ey⟩ <;>
    first
      | exact hc0 x y hx hy hxy (Fin.ext (by omega))
      | exact hc1 x y hx hy hxy (Fin.ext (by omega))
      | exact hcb x y hx hy hxy (Fin.ext (by omega))
      | omega

/-! ### The left-out vertex fits a 3-part -/

theorem filter3_length {α : Type} (A B C : α → Prop) (hAB : ∀ a, A a → ¬ B a)
    (hAC : ∀ a, A a → ¬ C a) (hBC : ∀ a, B a → ¬ C a) :
    ∀ l : List α, (l.filter (fun a => decide (A a))).length +
      (l.filter (fun a => decide (B a))).length +
      (l.filter (fun a => decide (C a))).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have ih := filter3_length A B C hAB hAC hBC l
    by_cases hA : A a
    · have hB := hAB a hA
      have hC := hAC a hA
      simp only [List.filter_cons, decide_eq_true hA, decide_eq_false hB, decide_eq_false hC,
        if_true, List.length_cons]
      simp only [Bool.false_eq_true, if_false]
      omega
    · by_cases hB : B a
      · have hC := hBC a hB
        simp only [List.filter_cons, decide_eq_false hA, decide_eq_true hB, decide_eq_false hC,
          if_true, List.length_cons]
        simp only [Bool.false_eq_true, if_false]
        omega
      · by_cases hC : C a
        · simp only [List.filter_cons, decide_eq_false hA, decide_eq_false hB, decide_eq_true hC,
            if_true, List.length_cons]
          simp only [Bool.false_eq_true, if_false]
          omega
        · simp only [List.filter_cons, decide_eq_false hA, decide_eq_false hB, decide_eq_false hC,
            List.length_cons]
          simp only [Bool.false_eq_true, if_false]
          omega

theorem list_le3 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 3 →
    ∃ z1 z2 z3, ∀ z, z ∈ l → z = z1 ∨ z = z2 ∨ z = z3
  | [], _ => ⟨d, d, d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, a, a, fun z h => Or.inl (by simpa using h)⟩
  | [a, b], _ => ⟨a, b, b, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (by simpa using e))⟩
  | [a, b, c], _ => ⟨a, b, c, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (by simpa using e))⟩
  | _ :: _ :: _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

theorem list_le2 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 2 →
    ∃ z1 z2, ∀ z, z ∈ l → z = z1 ∨ z = z2
  | [], _ => ⟨d, d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, a, fun z h => Or.inl (by simpa using h)⟩
  | [a, b], _ => ⟨a, b, fun z h => by
      rcases List.mem_cons.mp h with e | e
      · exact Or.inl e
      · exact Or.inr (by simpa using e)⟩
  | _ :: _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

theorem list_le1 {α : Type} (d : α) : ∀ l : List α, l.length ≤ 1 →
    ∃ z1, ∀ z, z ∈ l → z = z1
  | [], _ => ⟨d, fun z h => absurd h (by simp)⟩
  | [a], _ => ⟨a, fun z h => by simpa using h⟩
  | _ :: _ :: _, h => absurd h (by simp only [List.length_cons]; omega)

/-- **The left-out vertex fits a 3-part.**  In a graph with maximum degree at most 9 that has no
8-colouring, the left-out vertex of a (3,3,2) partition has at most three neighbours in `P0` or
at most three in `P1`. -/
theorem start_fits {n : Nat} {G : Graph n} (hd : G.MaxDegLE 9) (hnc : ¬ G.Colourable 8)
    (p : Part G.adj) :
    (∃ z1 z2 z3, ∀ z, p.P0 z → G.adj p.u z → z = z1 ∨ z = z2 ∨ z = z3) ∨
    (∃ z1 z2 z3, ∀ z, p.P1 z → G.adj p.u z → z = z1 ∨ z = z2 ∨ z = z3) := by
  obtain ⟨l, hl, hmem⟩ := hd p.u
  have hsum := filter3_length p.P0 p.P1 p.Pb p.d01 p.d0b p.d1b l
  have m0 : ∀ z, p.P0 z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.P0 a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  have m1 : ∀ z, p.P1 z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.P1 a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  have mb : ∀ z, p.Pb z → G.adj p.u z → z ∈ l.filter (fun a => decide (p.Pb a)) :=
    fun z hz ha => List.mem_filter.mpr ⟨hmem z ha, decide_eq_true hz⟩
  -- at least three neighbours in P0
  have g0 : ¬ (l.filter (fun a => decide (p.P0 a))).length ≤ 2 := by
    intro h
    obtain ⟨a1, a2, ha⟩ := list_le2 p.u _ h
    obtain ⟨c0, hc0⟩ := p.col0
    have hext := extend_le_two G.adj G.symm G.irrefl p.P0 c0 hc0 p.u a1 a2 p.u0
      (fun z hz hz' => ha z (m0 z hz hz')) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    apply hnc
    refine glue8 G (fun z => p.P0 z ∨ z = p.u) p.P1 p.Pb ?_ hext p.col1 p.colb
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have g1 : ¬ (l.filter (fun a => decide (p.P1 a))).length ≤ 2 := by
    intro h
    obtain ⟨a1, a2, ha⟩ := list_le2 p.u _ h
    obtain ⟨c1, hc1⟩ := p.col1
    have hext := extend_le_two G.adj G.symm G.irrefl p.P1 c1 hc1 p.u a1 a2 p.u1
      (fun z hz hz' => ha z (m1 z hz hz')) (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    apply hnc
    refine glue8 G p.P0 (fun z => p.P1 z ∨ z = p.u) p.Pb ?_ p.col0 hext p.colb
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr h)
  have gb : ¬ (l.filter (fun a => decide (p.Pb a))).length ≤ 1 := by
    intro h
    obtain ⟨a1, ha⟩ := list_le1 p.u _ h
    obtain ⟨cb, hcb⟩ := p.colb
    have hext := extend_le_one G.adj G.symm G.irrefl p.Pb cb hcb p.u a1
      (fun z hz hz' => ha z (mb z hz hz')) (0 : Fin 2) 1 (by decide)
    apply hnc
    refine glue8 G p.P0 p.P1 (fun z => p.Pb z ∨ z = p.u) ?_ p.col0 p.col1 hext
    intro z
    rcases p.cover z with h | h | h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  by_cases h0 : (l.filter (fun a => decide (p.P0 a))).length ≤ 3
  · obtain ⟨z1, z2, z3, hz⟩ := list_le3 p.u _ h0
    exact Or.inl ⟨z1, z2, z3, fun z hz0 ha => hz z (m0 z hz0 ha)⟩
  · have h1 : (l.filter (fun a => decide (p.P1 a))).length ≤ 3 := by omega
    obtain ⟨z1, z2, z3, hz⟩ := list_le3 p.u _ h1
    exact Or.inr ⟨z1, z2, z3, fun z hz1 ha => hz z (m1 z hz1 ha)⟩

/-! ### Positions -/

/-- Where each vertex is: the left-out vertex in the part `q`, the others in their parts. -/
noncomputable def locOf (p : Part adj) (q : Fin 3) (z : V) : Fin 3 :=
  if z = p.u then q else if p.P0 z then 0 else if p.P1 z then 1 else 2

theorem locOf_u (p : Part adj) (q : Fin 3) : locOf p q p.u = q := by
  unfold locOf
  rw [if_pos rfl]

theorem locOf_eq0 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 0 ↔ p.P0 z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h0⟩
    · rw [if_neg h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h0⟩

theorem locOf_eq1 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 1 ↔ p.P1 z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d01 z h0)⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [if_neg h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h h1⟩

theorem locOf_eq2 (p : Part adj) (q : Fin 3) (z : V) (hz : z ≠ p.u) :
    locOf p q z = 2 ↔ p.Pb z := by
  unfold locOf
  rw [if_neg hz]
  by_cases h0 : p.P0 z
  · rw [if_pos h0]
    exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d0b z h0)⟩
  · rw [if_neg h0]
    by_cases h1 : p.P1 z
    · rw [if_pos h1]
      exact ⟨fun e => absurd e (by decide), fun h => absurd h (p.d1b z h1)⟩
    · rw [if_neg h1]
      refine ⟨fun _ => ?_, fun _ => rfl⟩
      rcases p.cover z with h | h | h | h
      · exact absurd h hz
      · exact absurd h h0
      · exact absurd h h1
      · exact h

/-! ## The skeleton -/

/-! ### The counterexample -/

/-- The graph with every edge at `v` removed. -/
def Graph.delete {n : Nat} (G : Graph n) (v : Fin n) : Graph n where
  adj := fun x y => G.adj x y ∧ x ≠ v ∧ y ≠ v
  symm := fun x y h => ⟨G.symm x y h.1, h.2.2, h.2.1⟩
  irrefl := fun x h => G.irrefl x h.1

/-- A counterexample to the K6 statement. -/
structure Counter {n : Nat} (G : Graph n) : Prop where
  deg : G.MaxDegLE 9
  ncol : ¬ G.Colourable 8
  nok6 : ¬ G.HasClique 6

/-- A critical counterexample: removing any vertex that has a neighbour leaves an 8-colourable
graph. -/
structure CritCounter {n : Nat} (G : Graph n) : Prop extends Counter G where
  crit : ∀ v, (∃ w, G.adj v w) → (G.delete v).Colourable 8

/-- A graph with fewer edges has no larger degrees, is no harder to colour and has no new clique. -/
theorem Counter.sub {n : Nat} {G G' : Graph n} (hG : Counter G)
    (hsub : ∀ x y, G'.adj x y → G.adj x y) (hc : ¬ G'.Colourable 8) : Counter G' := by
  refine ⟨?_, hc, ?_⟩
  · intro v
    obtain ⟨l, hl, hw⟩ := hG.deg v
    exact ⟨l, hl, fun w h => hw w (hsub v w h)⟩
  · intro hk
    obtain ⟨l, hlen, hnd, hadj⟩ := hk
    exact hG.nok6 ⟨l, hlen, hnd, fun x hx y hy hxy => hsub x y (hadj x hx y hy hxy)⟩

theorem Graph.colourable_sub {n k : Nat} {G G' : Graph n}
    (hsub : ∀ x y, G'.adj x y → G.adj x y) (h : G.Colourable k) : G'.Colourable k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x y hxy => hc x y (hsub x y hxy)⟩

/-- **A2.**  A counterexample gives a critical counterexample on the same vertex set: go through
the vertices in order and remove the edges at a vertex whenever that leaves a counterexample. -/
theorem critical {n : Nat} {G : Graph n} (hG : Counter G) : ∃ G' : Graph n, CritCounter G' := by
  have key : ∀ k, ∃ G' : Graph n, Counter G' ∧
      ∀ v : Fin n, v.val < k → (∃ w, G'.adj v w) → (G'.delete v).Colourable 8 := by
    intro k
    induction k with
    | zero => exact ⟨G, hG, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨G', hG', hcrit⟩ := ih
      by_cases hk : k < n
      · by_cases hcase : (∃ w, G'.adj ⟨k, hk⟩ w) ∧ ¬ (G'.delete ⟨k, hk⟩).Colourable 8
        · refine ⟨G'.delete ⟨k, hk⟩, hG'.sub (fun x y h => h.1) hcase.2, ?_⟩
          intro u hu hw
          by_cases huk : u = ⟨k, hk⟩
          · obtain ⟨w, hw⟩ := hw
            exact absurd huk hw.2.1
          · have hlt : u.val < k := by
              have hne : u.val ≠ k := fun h => huk (Fin.ext h)
              omega
            obtain ⟨w, hw⟩ := hw
            have h1 := hcrit u hlt ⟨w, hw.1⟩
            exact Graph.colourable_sub (G := G'.delete u) (G' := (G'.delete ⟨k, hk⟩).delete u)
              (fun x y h => ⟨h.1.1, h.2.1, h.2.2⟩) h1
        · refine ⟨G', hG', ?_⟩
          intro u hu hw
          by_cases huk : u = ⟨k, hk⟩
          · apply Classical.byContradiction
            intro hnc
            apply hcase
            rw [huk] at hw hnc
            exact ⟨hw, hnc⟩
          · have hlt : u.val < k := by
              have hne : u.val ≠ k := fun h => huk (Fin.ext h)
              omega
            exact hcrit u hlt hw
      · refine ⟨G', hG', ?_⟩
        intro u _ hw
        exact hcrit u (by have := u.isLt; omega) hw
  obtain ⟨G', hG', hcrit⟩ := key n
  exact ⟨G', ⟨hG', fun v hw => hcrit v v.isLt hw⟩⟩

/-! ### Walks: the bare sequence -/

variable {V : Type} {adj : V → V → Prop}

/-- `y` can be reached from `x` inside one part. -/
inductive Reach (adj : V → V → Prop) (l : V → Fin 3) : V → V → Prop
  | refl (x : V) : Reach adj l x x
  | step {x y z : V} : Reach adj l x y → l z = l y → adj y z → Reach adj l x z

/-- A sequence of moves: where each vertex is at each time, and which vertex moves. -/
structure Seq (adj : V → V → Prop) where
  N : Nat
  loc : Nat → V → Fin 3
  mv : Nat → V
  start : V
  mv_loc : ∀ t, t < N → loc (t + 1) (mv t) ≠ loc t (mv t)
  frame : ∀ t, t < N → ∀ z, z ≠ mv t → loc (t + 1) z = loc t z
  once : ∀ s t, s < N → t < N → mv s = mv t → s = t
  start_fixed : ∀ t, t < N → mv t ≠ start

/-- The vertex left out at time `t`: the start vertex, then the vertex that has just moved. -/
def Seq.des (S : Seq adj) : Nat → V
  | 0 => S.start
  | k + 1 => S.mv k

/-- The active component at time `t`: the component of the left-out vertex in its part. -/
def Seq.act (S : Seq adj) (t : Nat) (x : V) : Prop :=
  Reach adj (S.loc t) (S.des t) x

/-- `x` has not moved before time `t` and is not the start vertex. -/
def Seq.Fresh (S : Seq adj) (t : Nat) (x : V) : Prop :=
  x ≠ S.start ∧ ∀ s, s < t → S.mv s ≠ x

/-- `u` has at most three neighbours in the part `p`. -/
def DegLe3At (adj : V → V → Prop) (l : V → Fin 3) (p : Fin 3) (u : V) : Prop :=
  ∃ z1 z2 z3 : V, ∀ z, l z = p → adj u z → z = z1 ∨ z = z2 ∨ z = z3

/-- **Optimal.**  With the parts given by `l` and the vertex `d` left out, the partition is a
size-first minimum: the bipartite part as large as possible, then as few edges inside parts as
possible (`Part.IsMin`, `Exchange.lean`). -/
def OptimalFor (adj : V → V → Prop) (l : V → Fin 3) (d : V) : Prop :=
  ∃ P : Part adj, P.u = d ∧
    (∀ z, P.P0 z ↔ (l z = 0 ∧ z ≠ d)) ∧
    (∀ z, P.P1 z ↔ (l z = 1 ∧ z ≠ d)) ∧
    (∀ z, P.Pb z ↔ (l z = 2 ∧ z ≠ d)) ∧ P.IsMin

/-- **Fits.**  The left-out vertex `d` just fails to fit in the part where `l` puts it: at most
three other neighbours there if it is a 3-part, at most two if it is the bipartite part. -/
def FitsFor (adj : V → V → Prop) (l : V → Fin 3) (d : V) : Prop :=
  (l d ≠ 2 → DegLe3At adj l (l d) d) ∧ (l d = 2 → DegLe2At adj l d)

def Seq.OptimalAt (S : Seq adj) (t : Nat) : Prop := OptimalFor adj (S.loc t) (S.des t)

def Seq.FitsAt (S : Seq adj) (t : Nat) : Prop := FitsFor adj (S.loc t) (S.des t)

/-! ### The rules

The rules speak about one step: the parts `l`, the left-out vertex `d`, the set `F` of vertices
that may still move, the vertex `y` that moves and the part `q` it moves to. -/

/-- `z` is in the component of the bipartite part that `g` would enter. -/
def Tgt (adj : V → V → Prop) (l : V → Fin 3) (g z : V) : Prop :=
  ∃ y, l y = 2 ∧ adj g y ∧ Reach adj l y z

/-- The entry of `g` would exhaust its target: no vertex there may still move. -/
def ExhEntry (adj : V → V → Prop) (l : V → Fin 3) (F : V → Prop) (g : V) : Prop :=
  ∀ z, Tgt adj l g z → ¬ F z

/-- The target of `g` is a K2 component. -/
def K2Tgt (adj : V → V → Prop) (l : V → Fin 3) (g : V) : Prop :=
  ∃ y y', ∀ z, Tgt adj l g z → z = y ∨ z = y'

/-- The active component has more than three vertices. -/
def Long (adj : V → V → Prop) (l : V → Fin 3) (d : V) : Prop :=
  ¬ ∃ a b c, ∀ w, Reach adj l d w → w = a ∨ w = b ∨ w = c

/-- Every neighbour of `c` in the part `q` is a neighbour of the left-out vertex: the club that
`c` would join in `q` is joined to the latest entrant. -/
def JoinedExit (adj : V → V → Prop) (l : V → Fin 3) (d c : V) (q : Fin 3) : Prop :=
  ∀ z, l z = q → adj c z → adj d z

/-- **The rules for one step.**
* `s3f`: from a K4 of a 3-part, if a vertex that may still move has at most three neighbours in
  the other 3-part, the move goes to the other 3-part.
* `fe`, `k2pref`: otherwise the move goes into the bipartite part; an entry that does not exhaust
  its target is chosen if there is one, and among those a K2 component before a longer path.
* `canon`: canonical exit: from an active component of the bipartite part, a neighbour of the
  latest entrant leaves, if one may still move.
* `cprime`: rule C′: at a fresh long cycle, the exit is one whose club is not joined to the
  entrant, if there is one. -/
structure StepOK (adj : V → V → Prop) (l : V → Fin 3) (d : V) (F : V → Prop) (y : V) (q : Fin 3) :
    Prop where
  s3f : ∀ p q' : Fin 3, p ≠ 2 → q' ≠ 2 → p ≠ q' → l y = p →
    (∃ g, Reach adj l d g ∧ F g ∧ DegLe3At adj l q' g) → q = q'
  fe : l y ≠ 2 → q = 2 →
    (∃ g, Reach adj l d g ∧ F g ∧ ¬ ExhEntry adj l F g) → ¬ ExhEntry adj l F y
  k2pref : l y ≠ 2 → q = 2 →
    (∃ g, Reach adj l d g ∧ F g ∧ K2Tgt adj l g ∧ ¬ ExhEntry adj l F g) → K2Tgt adj l y
  canon : l d = 2 → (∃ c, Reach adj l d c ∧ adj d c ∧ F c) → adj d y
  cprime : l d = 2 → Long adj l d → (∀ z, Reach adj l d z → z ≠ d → F z) →
    JoinedExit adj l d y q →
    ∀ c q', Reach adj l d c → adj d c → F c → q' ≠ 2 → DegLe3At adj l q' c →
      JoinedExit adj l d c q'

/-- Every step of the sequence follows the rules. -/
def Rules (S : Seq adj) : Prop :=
  ∀ t, t < S.N → StepOK adj (S.loc t) (S.des t) (S.Fresh t) (S.mv t) (S.loc (t + 1) (S.mv t))

/-- **A walk**: a sequence of moves in which the vertex that moves is in the active component,
every partition is optimal, the left-out vertex just fails to fit where it is, the start vertex is
in a 3-part, and the rules are followed. -/
structure Walk (adj : V → V → Prop) extends Seq adj where
  mv_act : ∀ t, t < N → toSeq.act t (mv t)
  opt : ∀ t, t ≤ N → toSeq.OptimalAt t
  fits : ∀ t, t ≤ N → toSeq.FitsAt t
  start3 : loc 0 start ≠ 2
  rules : Rules toSeq

/-- The parts after `y` has moved to `q`. -/
noncomputable def nextLoc (l : V → Fin 3) (y : V) (q : Fin 3) (z : V) : Fin 3 :=
  if z = y then q else l z

/-- **A walk and one more legal move give a longer walk** (bookkeeping).  The move: a vertex `y`
of the active component that may still move goes to the part `q`; the partition with `y` left
out is optimal, `y` just fails to fit in `q`, and the step follows the rules. -/
theorem Walk.extend (W : Walk adj) (y : V) (q : Fin 3)
    (hact : W.toSeq.act W.N y) (hfresh : W.toSeq.Fresh W.N y) (hq : q ≠ W.loc W.N y)
    (hopt : OptimalFor adj (nextLoc (W.loc W.N) y q) y)
    (hfit : FitsFor adj (nextLoc (W.loc W.N) y q) y)
    (hrule : StepOK adj (W.loc W.N) (W.toSeq.des W.N) (W.toSeq.Fresh W.N) y q) :
    ∃ W' : Walk adj, W'.N = W.N + 1 := by
  let S : Seq adj :=
    { N := W.N + 1
      loc := fun t => if t ≤ W.N then W.loc t else nextLoc (W.loc W.N) y q
      mv := fun t => if t < W.N then W.mv t else y
      start := W.start
      mv_loc := by
        intro t ht
        by_cases h : t < W.N
        · have h1 : t + 1 ≤ W.N := h
          have h2 : t ≤ W.N := Nat.le_of_lt h
          show (if t + 1 ≤ W.N then W.loc (t + 1) else nextLoc (W.loc W.N) y q)
            (if t < W.N then W.mv t else y) ≠ (if t ≤ W.N then W.loc t else nextLoc (W.loc W.N) y q)
            (if t < W.N then W.mv t else y)
          rw [if_pos h1, if_pos h, if_pos h2]
          exact W.mv_loc t h
        · have ht' : t = W.N := by omega
          subst ht'
          show (if W.N + 1 ≤ W.N then W.loc (W.N + 1) else nextLoc (W.loc W.N) y q)
            (if W.N < W.N then W.mv W.N else y) ≠
            (if W.N ≤ W.N then W.loc W.N else nextLoc (W.loc W.N) y q)
            (if W.N < W.N then W.mv W.N else y)
          rw [if_neg (by omega), if_neg h, if_pos (Nat.le_refl _)]
          show (if y = y then q else W.loc W.N y) ≠ W.loc W.N y
          rw [if_pos rfl]
          exact hq
      frame := by
        intro t ht z hz
        by_cases h : t < W.N
        · have h1 : t + 1 ≤ W.N := h
          have h2 : t ≤ W.N := Nat.le_of_lt h
          have hz' : z ≠ W.mv t := by
            have e : (if t < W.N then W.mv t else y) = W.mv t := if_pos h
            intro hh
            exact hz (hh.trans e.symm)
          show (if t + 1 ≤ W.N then W.loc (t + 1) else nextLoc (W.loc W.N) y q) z =
            (if t ≤ W.N then W.loc t else nextLoc (W.loc W.N) y q) z
          rw [if_pos h1, if_pos h2]
          exact W.frame t h z hz'
        · have ht' : t = W.N := by omega
          subst ht'
          have hz' : z ≠ y := by
            have e : (if W.N < W.N then W.mv W.N else y) = y := if_neg h
            intro hh
            exact hz (hh.trans e.symm)
          show (if W.N + 1 ≤ W.N then W.loc (W.N + 1) else nextLoc (W.loc W.N) y q) z =
            (if W.N ≤ W.N then W.loc W.N else nextLoc (W.loc W.N) y q) z
          rw [if_neg (by omega), if_pos (Nat.le_refl _)]
          show (if z = y then q else W.loc W.N z) = W.loc W.N z
          rw [if_neg hz']
      once := by
        intro s t hs ht e
        have e' : (if s < W.N then W.mv s else y) = (if t < W.N then W.mv t else y) := e
        by_cases h1 : s < W.N
        · by_cases h2 : t < W.N
          · rw [if_pos h1, if_pos h2] at e'
            exact W.once s t h1 h2 e'
          · rw [if_pos h1, if_neg h2] at e'
            exact absurd e' (hfresh.2 s h1)
        · by_cases h2 : t < W.N
          · rw [if_neg h1, if_pos h2] at e'
            exact absurd e'.symm (hfresh.2 t h2)
          · omega
      start_fixed := by
        intro t ht
        show (if t < W.N then W.mv t else y) ≠ W.start
        by_cases h : t < W.N
        · rw [if_pos h]
          exact W.start_fixed t h
        · rw [if_neg h]
          exact hfresh.1 }
  have hloc : ∀ t, t ≤ W.N → S.loc t = W.loc t := fun t h => if_pos h
  have hlast : S.loc (W.N + 1) = nextLoc (W.loc W.N) y q := if_neg (by omega)
  have hmv : ∀ t, t < W.N → S.mv t = W.mv t := fun t h => if_pos h
  have hmvN : S.mv W.N = y := if_neg (Nat.lt_irrefl _)
  have hdes : ∀ t, t ≤ W.N → S.des t = W.toSeq.des t := by
    intro t ht
    cases t with
    | zero => rfl
    | succ k => exact hmv k ht
  have hdesN : S.des (W.N + 1) = y := hmvN
  have hfr : ∀ t, t ≤ W.N → S.Fresh t = W.toSeq.Fresh t := by
    intro t ht
    funext x
    apply propext
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨h1, fun s hs => by rw [← hmv s (by omega)]; exact h2 s hs⟩
    · intro ⟨h1, h2⟩
      exact ⟨h1, fun s hs => by rw [hmv s (by omega)]; exact h2 s hs⟩
  have hac : ∀ t, t ≤ W.N → S.act t = W.toSeq.act t := by
    intro t ht
    funext x
    show Reach adj (S.loc t) (S.des t) x = Reach adj (W.loc t) (W.toSeq.des t) x
    rw [hloc t ht, hdes t ht]
  refine ⟨{ toSeq := S, mv_act := ?_, opt := ?_, fits := ?_, start3 := ?_, rules := ?_ }, rfl⟩
  · intro t ht
    by_cases h : t < W.N
    · rw [hac t (Nat.le_of_lt h), hmv t h]
      exact W.mv_act t h
    · have ht' : t = W.N := by
        have : t < W.N + 1 := ht
        omega
      subst ht'
      rw [hac W.N (Nat.le_refl _), hmvN]
      exact hact
  · intro t ht
    by_cases h : t ≤ W.N
    · show OptimalFor adj (S.loc t) (S.des t)
      rw [hloc t h, hdes t h]
      exact W.opt t h
    · have ht' : t = W.N + 1 := by
        have : t ≤ W.N + 1 := ht
        omega
      subst ht'
      show OptimalFor adj (S.loc (W.N + 1)) (S.des (W.N + 1))
      rw [hlast, hdesN]
      exact hopt
  · intro t ht
    by_cases h : t ≤ W.N
    · show FitsFor adj (S.loc t) (S.des t)
      rw [hloc t h, hdes t h]
      exact W.fits t h
    · have ht' : t = W.N + 1 := by
        have : t ≤ W.N + 1 := ht
        omega
      subst ht'
      show FitsFor adj (S.loc (W.N + 1)) (S.des (W.N + 1))
      rw [hlast, hdesN]
      exact hfit
  · show S.loc 0 W.start ≠ 2
    rw [hloc 0 (Nat.zero_le _)]
    exact W.start3
  · intro t ht
    by_cases h : t < W.N
    · rw [hloc t (Nat.le_of_lt h), hdes t (Nat.le_of_lt h), hfr t (Nat.le_of_lt h), hmv t h,
        hloc (t + 1) h]
      exact W.rules t h
    · have ht' : t = W.N := by
        have : t < W.N + 1 := ht
        omega
      subst ht'
      rw [hloc W.N (Nat.le_refl _), hdes W.N (Nat.le_refl _), hfr W.N (Nat.le_refl _), hmvN, hlast]
      have e : nextLoc (W.loc W.N) y q y = q := if_pos rfl
      rw [e]
      exact hrule

/-! ### The decorated sequence -/

/-- `x` has not moved before time `t` and is not the start vertex (for a `Hist`). -/
def Fresh (H : Hist adj) (t : Nat) (x : V) : Prop :=
  x ≠ H.start ∧ ∀ s, s < t → H.mv s ≠ x

/-- The active component at the last time has no vertex that may still move. -/
def Exhausted (H : Hist adj) : Prop :=
  ∀ x, H.act H.N x → ¬ Fresh H H.N x

/-- The `Hist` describes the same sequence as the walk. -/
def Agrees (W : Walk adj) (H : Hist adj) : Prop :=
  H.N = W.N ∧ H.loc = W.loc ∧ H.mv = W.mv ∧ H.start = W.start ∧
    ∀ t, t ≤ W.N → ∀ x, H.act t x ↔ W.toSeq.act t x

/-- A walk together with its decoration. -/
structure Run (adj : V → V → Prop) where
  W : Walk adj
  H : Hist adj
  agree : Agrees W H

/-! ### The lemmas of the main line -/

/-- A size-first minimum partition whose left-out vertex has at most three neighbours in the
3-part `q` is a walk of length 0. -/
theorem walk0 (p : Part adj) (hmin : p.IsMin) (q : Fin 3) (hq : q ≠ 2)
    (hdeg : DegLe3At adj (locOf p q) q p.u) : ∃ W : Walk adj, W.N = 0 := by
  let S : Seq adj :=
    { N := 0, loc := fun _ => locOf p q, mv := fun _ => p.u, start := p.u,
      mv_loc := fun t h => absurd h (Nat.not_lt_zero t),
      frame := fun t h => absurd h (Nat.not_lt_zero t),
      once := fun s _ h => absurd h (Nat.not_lt_zero s),
      start_fixed := fun t h => absurd h (Nat.not_lt_zero t) }
  refine ⟨{ toSeq := S, mv_act := fun t h => absurd h (Nat.not_lt_zero t), opt := ?_, fits := ?_,
            start3 := ?_, rules := ?_ }, rfl⟩
  · intro t ht
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    refine ⟨p, rfl, ?_, ?_, ?_, hmin⟩
    · intro z
      constructor
      · intro hz
        have hne : z ≠ p.u := fun e => p.u0 (e ▸ hz)
        exact ⟨(locOf_eq0 p q z hne).mpr hz, hne⟩
      · intro ⟨hl, hne⟩
        exact (locOf_eq0 p q z hne).mp hl
    · intro z
      constructor
      · intro hz
        have hne : z ≠ p.u := fun e => p.u1 (e ▸ hz)
        exact ⟨(locOf_eq1 p q z hne).mpr hz, hne⟩
      · intro ⟨hl, hne⟩
        exact (locOf_eq1 p q z hne).mp hl
    · intro z
      constructor
      · intro hz
        have hne : z ≠ p.u := fun e => p.ub (e ▸ hz)
        exact ⟨(locOf_eq2 p q z hne).mpr hz, hne⟩
      · intro ⟨hl, hne⟩
        exact (locOf_eq2 p q z hne).mp hl
  · intro t ht
    have ht0 : t = 0 := Nat.le_zero.mp ht
    subst ht0
    refine ⟨fun _ => ?_, fun h => ?_⟩
    · show DegLe3At adj (locOf p q) (locOf p q p.u) p.u
      rw [locOf_u]
      exact hdeg
    · have h' : locOf p q p.u = 2 := h
      rw [locOf_u] at h'
      exact absurd h' hq
  · show locOf p q p.u ≠ 2
    rw [locOf_u]
    exact hq
  · exact fun t h => absurd h (Nat.not_lt_zero t)

/-- **Partition.**  A critical counterexample has an optimal (3,3,2) partition with one vertex left
out, and that vertex can be put in a 3-part where it has at most three neighbours: a walk of
length 0.  (Finiteness, `exists_isMin`; the count 3 + 3 + 2 ≤ 9, `start_fits`.)  PROVED. -/
theorem partition {n : Nat} {G : Graph n} (hG : CritCounter G) : ∃ W : Walk G.adj, W.N = 0 := by
  have hedge : ∃ v w, G.adj v w := by
    apply Classical.byContradiction
    intro h
    apply hG.ncol
    exact ⟨fun _ => ⟨0, by decide⟩, fun x y hxy => absurd ⟨x, y, hxy⟩ h⟩
  obtain ⟨v, w, hvw⟩ := hedge
  obtain ⟨c, hc⟩ := hG.crit v ⟨w, hvw⟩
  obtain ⟨p, hmin⟩ := exists_isMin (enumFin n) ((enumFin n).prod (enumFin n))
    (partOfColouring G v c (fun x y hxy hx hy => hc x y ⟨hxy, hx, hy⟩))
  rcases start_fits hG.deg hG.ncol p with ⟨z1, z2, z3, hz⟩ | ⟨z1, z2, z3, hz⟩
  · refine walk0 p hmin 0 (by decide) ⟨z1, z2, z3, ?_⟩
    intro z hl ha
    have hne : z ≠ p.u := by
      intro e
      rw [e] at ha
      exact G.irrefl _ ha
    exact hz z ((locOf_eq0 p 0 z hne).mp hl) ha
  · refine walk0 p hmin 1 (by decide) ⟨z1, z2, z3, ?_⟩
    intro z hl ha
    have hne : z ≠ p.u := by
      intro e
      rw [e] at ha
      exact G.irrefl _ ha
    exact hz z ((locOf_eq1 p 1 z hne).mp hl) ha

/-- **Structure (Lemma 4).**  In every partition of a walk the active component is a K4 of a 3-part
or an odd cycle of the bipartite part and a whole component; every vertex of it can be left out;
an active vertex has at most four neighbours in another 3-part; an unmoved vertex of a K4 that
sends into the bipartite part has two neighbours there.  In Lean: the walk has a `Hist`. -/
theorem structure_lemma {n : Nat} {G : Graph n} (hG : CritCounter G) (W : Walk G.adj) :
    ∃ H : Hist G.adj, Agrees W H := by
  sorry

/-- **A move exists.**  If the active component has a vertex that has not moved, the rules name
a vertex `y` and a part `q`: `y` is in the active component and has not moved, the partition with
`y` left out is again optimal (an exchange), `y` just fails to fit in `q` (degree 9: three
neighbours in its K4, at most four in the other 3-part, so two in the bipartite part unless S3F
applies; on a cycle two, so at most three in one of the 3-parts), and the step follows the
rules. -/
theorem move_exists {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) :
    ∃ (y : Fin n) (q : Fin 3), R.W.toSeq.act R.W.N y ∧ R.W.toSeq.Fresh R.W.N y ∧
      q ≠ R.W.loc R.W.N y ∧
      OptimalFor G.adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      FitsFor G.adj (nextLoc (R.W.loc R.W.N) y q) y ∧
      StepOK G.adj (R.W.loc R.W.N) (R.W.toSeq.des R.W.N) (R.W.toSeq.Fresh R.W.N) y q := by
  sorry

/-- **Shuffle.**  If the active component has a vertex that has not moved, there is a walk one
move longer.  From `move_exists` and `Walk.extend`. -/
theorem shuffle {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) : ∃ W' : Walk G.adj, W'.N = R.W.N + 1 := by
  obtain ⟨y, q, hact, hfresh, hq, hopt, hfit, hrule⟩ := move_exists hG R x hx hf
  exact R.W.extend y q hact hfresh hq hopt hfit hrule

/-- **No exhaustion, K4 of a 3-part** (Cranston–Rabern Lemma 9; Proposition L9). -/
theorem no_exhaust_three {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x ≠ 2) : ¬ Exhausted R.H := by
  sorry

/-- **No exhaustion, triangle of the bipartite part** (the K2 lemma).  The witness case is
`Hist.witness_K6'`; the frame for the other cases is `Hist.sender_idle_or_once`. -/
theorem no_exhaust_edge {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj)
    (x a b c : Fin n) (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x = 2)
    (htri : ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.H := by
  sorry

/-- **No exhaustion, longer odd cycle of the bipartite part** (Theorem T′). -/
theorem no_exhaust_path {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hl : R.H.loc R.H.N x = 2)
    (hlong : ¬ ∃ a b c, ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.H := by
  sorry

/-- **Too long (pigeonhole).**  Every vertex moves at most once, so a sequence has at most as many
moves as there are vertices. -/
theorem too_long {n : Nat} {adj : Fin n → Fin n → Prop} (S : Seq adj) : S.N ≤ n := by
  have hinj : Function.Injective (fun i : Fin S.N => S.mv i.val) := by
    intro a b h
    exact Fin.ext (S.once a.val b.val a.isLt b.isLt h)
  have h := Fintype.card_le_of_injective _ hinj
  simpa using h

/-! ### The main line, proved from the lemmas above -/

/-- **Supply.**  The active component of a run always has a vertex that has not moved. -/
theorem supply {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) :
    ∃ x, R.H.act R.H.N x ∧ Fresh R.H R.H.N x := by
  apply Classical.byContradiction
  intro hno
  have hex : Exhausted R.H := fun x hx hf => hno ⟨x, hx, hf⟩
  obtain ⟨ar, har, _⟩ := R.H.arrival R.H.N (Nat.le_refl _)
  by_cases hl : R.H.loc R.H.N ar = 2
  · by_cases ht : ∃ a b c, ∀ w, R.H.act R.H.N w → w = a ∨ w = b ∨ w = c
    · obtain ⟨a, b, c, h⟩ := ht
      exact no_exhaust_edge hG R ar a b c har hl h hex
    · exact no_exhaust_path hG R ar har hl ht hex
  · exact no_exhaust_three hG R ar har hl hex

/-- **Step.**  A walk can be made one move longer. -/
theorem step {n : Nat} {G : Graph n} (hG : CritCounter G) (W : Walk G.adj) :
    ∃ W' : Walk G.adj, W'.N = W.N + 1 := by
  obtain ⟨H, hWH⟩ := structure_lemma hG W
  obtain ⟨x, hx, hf⟩ := supply hG ⟨W, H, hWH⟩
  exact shuffle hG ⟨W, H, hWH⟩ x hx hf

/-- **Walks of every length.** -/
theorem walks {n : Nat} {G : Graph n} (hG : CritCounter G) : ∀ N, ∃ W : Walk G.adj, W.N = N := by
  intro N
  induction N with
  | zero => exact partition hG
  | succ k ih =>
    obtain ⟨W, hW⟩ := ih
    obtain ⟨W', hW'⟩ := step hG W
    exact ⟨W', by rw [hW', hW]⟩

/-- **K6 at Δ = 9.**  A graph with maximum degree at most 9 that is not 8-colourable contains a
K6.  Proved from the `sorry` lemmas above. -/
theorem k6_at_nine : K6Statement := by
  intro n G hd hc
  apply Classical.byContradiction
  intro hk
  obtain ⟨G', hG'⟩ := critical (G := G) ⟨hd, hc, hk⟩
  obtain ⟨W, hW⟩ := walks hG' (n + 1)
  have h := too_long W.toSeq
  omega

end Konigsberg.Areas.Coloring.Mozhan
