/-
THE SKELETON.  The main line of the proof of K6 at Δ = 9, top down.

SCRATCH COPY of bkdb `lean/BK/Skeleton.lean` (which is the master; `sh lean/skeleton.sh` there lists
the lemmas that are still `sorry`).  **This file contains `sorry`.**  Here `too_long` uses mathlib.  The theorem `k6_at_nine` at the end
is proved from them; when the list is empty the theorem is proved.

The proof in one paragraph.  Take a counterexample that is critical.  Give it an optimal
(3,3,2) partition with one vertex left out, and move vertices one at a time according to fixed
rules, each vertex at most once: a *run*.  Two facts keep a run going for ever: a vertex of the
active component that has not moved can always move (`progress`), and the active component always
has such a vertex (`supply`).  So there are runs of every length (`runs`).  But a run cannot be
longer than the number of vertices (`too_long`).

    k6_at_nine
    ├── critical           a counterexample gives a critical one                       PROVED
    ├── runs               runs of every length                                        proved from:
    │   ├── start          a run of length 0 exists                                    sorry (A3, A4)
    │   └── step           a run can be made one move longer                           proved from:
    │       ├── supply     the active component has a vertex that has not moved        proved from:
    │       │   ├── no_exhaust_three   the active component is a K4 of a 3-part        sorry (B2)
    │       │   ├── no_exhaust_edge    it is a triangle of the bipartite part          sorry (B1)
    │       │   └── no_exhaust_path    it is a longer odd cycle                        sorry (B3)
    │       └── progress   a vertex that has not moved can move                        sorry (A4, A5)
    └── too_long           a run is no longer than the number of vertices              PROVED

`Rules` is PARTIAL: it states S3F only.  The rules for the bipartite part (the K2 preference,
canonical exit, rule C′) are not yet stated; `no_exhaust_path` needs them and is not provable until
they are added.  They belong in `Rules`, so adding them changes no statement below.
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

/-! ### Runs -/

variable {V : Type} {adj : V → V → Prop}

/-- `x` has not moved before time `t` and is not the start vertex. -/
def Fresh (H : Hist adj) (t : Nat) (x : V) : Prop :=
  x ≠ H.start ∧ ∀ s, s < t → H.mv s ≠ x

/-- The partition at time `t` with the active vertex `u` left out. -/
def Hist.partAt (H : Hist adj) (t : Nat) (ht : t ≤ H.N) (u : V) (hu : H.act t u) : Part adj where
  u := u
  P0 := fun z => H.loc t z = 0 ∧ z ≠ u
  P1 := fun z => H.loc t z = 1 ∧ z ≠ u
  Pb := fun z => H.loc t z = 2 ∧ z ≠ u
  cover := by
    intro z
    by_cases hz : z = u
    · exact Or.inl hz
    · have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases h3 (H.loc t z) with h | h | h
      · exact Or.inr (Or.inl ⟨h, hz⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hz⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hz⟩))
  u0 := fun h => h.2 rfl
  u1 := fun h => h.2 rfl
  ub := fun h => h.2 rfl
  d01 := by
    intro z h0 h1
    have h := h0.1.symm.trans h1.1
    exact absurd h (by decide)
  d0b := by
    intro z h0 h1
    have h := h0.1.symm.trans h1.1
    exact absurd h (by decide)
  d1b := by
    intro z h0 h1
    have h := h0.1.symm.trans h1.1
    exact absurd h (by decide)
  col0 := by
    obtain ⟨c0, _, _, h0, _, _⟩ := H.good t ht u hu
    exact ⟨c0, h0⟩
  col1 := by
    obtain ⟨_, c1, _, _, h1, _⟩ := H.good t ht u hu
    exact ⟨c1, h1⟩
  colb := by
    obtain ⟨_, _, c2, _, _, h2⟩ := H.good t ht u hu
    exact ⟨c2, h2⟩

/-- Every partition of the sequence is a size-first minimum: the bipartite part as large as
possible, then as few edges inside parts as possible. -/
def Hist.Optimal (H : Hist adj) : Prop :=
  ∀ t (ht : t ≤ H.N) u (hu : H.act t u), (H.partAt t ht u hu).IsMin

/-- `u` has at most three neighbours in the part `p`. -/
def DegLe3At (adj : V → V → Prop) (l : V → Fin 3) (p : Fin 3) (u : V) : Prop :=
  ∃ z1 z2 z3 : V, ∀ z, l z = p → adj u z → z = z1 ∨ z = z2 ∨ z = z3

/-- The rules for choosing the move.  **PARTIAL: S3F only** (see the head of the file).
S3F: when the active component is a K4 of a 3-part and one of its vertices that has not moved has
at most three neighbours in the other 3-part, the move goes to the other 3-part. -/
structure Rules (H : Hist adj) : Prop where
  s3f : ∀ t, t < H.N → ∀ p q : Fin 3, p ≠ 2 → q ≠ 2 → p ≠ q → H.loc t (H.mv t) = p →
    (∃ g, H.act t g ∧ Fresh H t g ∧ DegLe3At adj (H.loc t) q g) → H.loc (t + 1) (H.mv t) = q

/-- A run: a move sequence through optimal partitions that follows the rules. -/
structure Run (adj : V → V → Prop) extends Hist adj where
  opt : toHist.Optimal
  rules : Rules toHist

/-- The active component at the last time has no vertex that may still move. -/
def Exhausted (H : Hist adj) : Prop :=
  ∀ x, H.act H.N x → ¬ Fresh H H.N x

/-! ### The lemmas of the main line -/

/-- **Start (A3, A4).**  A critical counterexample has an optimal (3,3,2) partition with one vertex
left out; with Lemma 4 this is a run of length 0. -/
theorem start {n : Nat} {G : Graph n} (hG : CritCounter G) : ∃ R : Run G.adj, R.N = 0 := by
  sorry

/-- **Progress (A4, A5).**  If the active component has a vertex that has not moved, the rules name
a move, the partition after the move is again optimal, and Lemma 4 holds again: there is a run one
move longer.  (A move is never blocked: two consecutive active components that are joined give a
K6 or a reducible subgraph.) -/
theorem progress {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.act R.N x) (hf : Fresh R.toHist R.N x) : ∃ R' : Run G.adj, R'.N = R.N + 1 := by
  sorry

/-- **No exhaustion, K4 of a 3-part (B2; Cranston–Rabern Lemma 9, Proposition L9).** -/
theorem no_exhaust_three {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.act R.N x) (hl : R.loc R.N x ≠ 2) : ¬ Exhausted R.toHist := by
  sorry

/-- **No exhaustion, triangle of the bipartite part (B1; the K2 lemma).**  The witness case is
`Hist.witness_K6'`. -/
theorem no_exhaust_edge {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj)
    (x a b c : Fin n) (hx : R.act R.N x) (hl : R.loc R.N x = 2)
    (htri : ∀ w, R.act R.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.toHist := by
  sorry

/-- **No exhaustion, longer odd cycle of the bipartite part (B3; Theorem T′).**  NOT PROVABLE AS
STATED until the rules for the bipartite part are added to `Rules`. -/
theorem no_exhaust_path {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.act R.N x) (hl : R.loc R.N x = 2)
    (hlong : ¬ ∃ a b c, ∀ w, R.act R.N w → w = a ∨ w = b ∨ w = c) : ¬ Exhausted R.toHist := by
  sorry

/-- **Too long (pigeonhole).**  Every vertex moves at most once, so a move sequence has at most as
many moves as there are vertices. -/
theorem too_long {n : Nat} {adj : Fin n → Fin n → Prop} (H : Hist adj) : H.N ≤ n := by
  have hinj : Function.Injective (fun i : Fin H.N => H.mv i.val) := by
    intro a b h
    exact Fin.ext (H.once a.val b.val a.isLt b.isLt h)
  have h := Fintype.card_le_of_injective _ hinj
  simpa using h

/-! ### The main line, proved from the lemmas above -/

/-- **Supply.**  The active component of a run always has a vertex that has not moved. -/
theorem supply {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) :
    ∃ x, R.act R.N x ∧ Fresh R.toHist R.N x := by
  apply Classical.byContradiction
  intro hno
  have hex : Exhausted R.toHist := fun x hx hf => hno ⟨x, hx, hf⟩
  obtain ⟨ar, har, _⟩ := R.toHist.arrival R.N (Nat.le_refl _)
  by_cases hl : R.loc R.N ar = 2
  · by_cases ht : ∃ a b c, ∀ w, R.act R.N w → w = a ∨ w = b ∨ w = c
    · obtain ⟨a, b, c, h⟩ := ht
      exact no_exhaust_edge hG R ar a b c har hl h hex
    · exact no_exhaust_path hG R ar har hl ht hex
  · exact no_exhaust_three hG R ar har hl hex

/-- **Step.**  A run can be made one move longer. -/
theorem step {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) :
    ∃ R' : Run G.adj, R'.N = R.N + 1 := by
  obtain ⟨x, hx, hf⟩ := supply hG R
  exact progress hG R x hx hf

/-- **Runs of every length.** -/
theorem runs {n : Nat} {G : Graph n} (hG : CritCounter G) : ∀ N, ∃ R : Run G.adj, R.N = N := by
  intro N
  induction N with
  | zero => exact start hG
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨R', hR'⟩ := step hG R
    exact ⟨R', by rw [hR', hR]⟩

/-- **K6 at Δ = 9.**  A graph with maximum degree at most 9 that is not 8-colourable contains a
K6.  Proved from the `sorry` lemmas above. -/
theorem k6_at_nine : K6Statement := by
  intro n G hd hc
  apply Classical.byContradiction
  intro hk
  obtain ⟨G', hG'⟩ := critical (G := G) ⟨hd, hc, hk⟩
  obtain ⟨R, hR⟩ := runs hG' (n + 1)
  have h := too_long R.toHist
  omega

end Konigsberg.Areas.Coloring.Mozhan
