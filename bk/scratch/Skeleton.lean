/-
THE SKELETON.  The main line of the proof of K6 at Δ = 9, top down.

SCRATCH COPY of bkdb `lean/BK/Skeleton.lean` (which is the master; `sh lean/skeleton.sh` there lists
the lemmas that are still `sorry`).  **This file contains `sorry`.**  Here `too_long` uses mathlib.  The theorem `k6_at_nine` at the end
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
    │   ├── partition      an optimal partition exists: a walk of length 0             sorry
    │   └── step           a walk can be made one move longer                          proved from:
    │       ├── structure_lemma   Lemma 4 for every partition of a walk                sorry
    │       ├── supply     the active component has a vertex that has not moved        proved from:
    │       │   ├── no_exhaust_three   the active component is a K4 of a 3-part        sorry
    │       │   ├── no_exhaust_edge    it is a triangle of the bipartite part          sorry
    │       │   └── no_exhaust_path    it is a longer odd cycle                        sorry
    │       └── shuffle    a vertex that has not moved can move; optimality is kept    sorry
    └── too_long           a walk is no longer than the number of vertices             PROVED

Two kinds of object.  A `Walk` is bare: where each vertex is at each time, which vertex moves,
that every partition is optimal, and that the rules are followed.  Nothing about K4s, cycles or
degrees is part of it.  A `Hist` (`History.lean`) is the decorated sequence that the exhaustion
lemmas work in: it carries Lemma 4 as fields.  `structure_lemma` is the only bridge from the first
to the second, so Lemma 4 is proved once and `partition` and `shuffle` do not carry it.

`Rules` states the full rule set of `docs/LEMMA9_AUDIT.md` §5 and `research/swap/hist/CANONICAL.md`
§14: S3F; the order of targets in the bipartite part (an entry that does not exhaust before one
that does; a K2 component before a long path); canonical exit; rule C′.  These statements have not
been tested against a formal proof of the lemmas that use them.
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

/-- The partition at time `t`, with the left-out vertex left out, is a size-first minimum: the
bipartite part as large as possible, then as few edges inside parts as possible
(`Part.IsMin`, `Exchange.lean`). -/
def Seq.OptimalAt (S : Seq adj) (t : Nat) : Prop :=
  ∃ P : Part adj, P.u = S.des t ∧
    (∀ z, P.P0 z ↔ (S.loc t z = 0 ∧ z ≠ S.des t)) ∧
    (∀ z, P.P1 z ↔ (S.loc t z = 1 ∧ z ≠ S.des t)) ∧
    (∀ z, P.Pb z ↔ (S.loc t z = 2 ∧ z ≠ S.des t)) ∧ P.IsMin

/-- The left-out vertex just fails to fit in its part: at most three other neighbours there if it
is a 3-part, at most two if it is the bipartite part. -/
def Seq.FitsAt (S : Seq adj) (t : Nat) : Prop :=
  (S.loc t (S.des t) ≠ 2 → DegLe3At adj (S.loc t) (S.loc t (S.des t)) (S.des t)) ∧
  (S.loc t (S.des t) = 2 → DegLe2At adj (S.loc t) (S.des t))

/-! ### The rules -/

/-- `z` is in the component of the bipartite part that `g` would enter. -/
def Seq.Tgt (S : Seq adj) (t : Nat) (g z : V) : Prop :=
  ∃ y, S.loc t y = 2 ∧ adj g y ∧ Reach adj (S.loc t) y z

/-- The entry of `g` would exhaust its target: no vertex there may still move. -/
def Seq.ExhEntry (S : Seq adj) (t : Nat) (g : V) : Prop :=
  ∀ z, S.Tgt t g z → ¬ S.Fresh t z

/-- The target of `g` is a K2 component. -/
def Seq.K2Tgt (S : Seq adj) (t : Nat) (g : V) : Prop :=
  ∃ y y', ∀ z, S.Tgt t g z → z = y ∨ z = y'

/-- The active component has more than three vertices. -/
def Seq.Long (S : Seq adj) (t : Nat) : Prop :=
  ¬ ∃ a b c, ∀ w, S.act t w → w = a ∨ w = b ∨ w = c

/-- Every neighbour of `c` in the part `q` is a neighbour of the left-out vertex: the club that
`c` would join in `q` is joined to the latest entrant. -/
def Seq.JoinedExit (S : Seq adj) (t : Nat) (c : V) (q : Fin 3) : Prop :=
  ∀ z, S.loc t z = q → adj c z → adj (S.des t) z

/-- **The rules for choosing the move.**
* `s3f`: from a K4 of a 3-part, if a vertex that has not moved has at most three neighbours in
  the other 3-part, the move goes to the other 3-part.
* `fe`, `k2pref`: otherwise the move goes into the bipartite part; an entry that does not exhaust
  its target is chosen if there is one, and among those a K2 component before a longer path.
* `canon`: canonical exit: from an active component of the bipartite part, a neighbour of the
  latest entrant leaves.
* `cprime`: rule C′: at a fresh long cycle, the exit is one whose club is not joined to the
  entrant, if there is one. -/
structure Rules (S : Seq adj) : Prop where
  s3f : ∀ t, t < S.N → ∀ p q : Fin 3, p ≠ 2 → q ≠ 2 → p ≠ q → S.loc t (S.mv t) = p →
    (∃ g, S.act t g ∧ S.Fresh t g ∧ DegLe3At adj (S.loc t) q g) → S.loc (t + 1) (S.mv t) = q
  fe : ∀ t, t < S.N → S.loc t (S.mv t) ≠ 2 → S.loc (t + 1) (S.mv t) = 2 →
    (∃ g, S.act t g ∧ S.Fresh t g ∧ ¬ S.ExhEntry t g) → ¬ S.ExhEntry t (S.mv t)
  k2pref : ∀ t, t < S.N → S.loc t (S.mv t) ≠ 2 → S.loc (t + 1) (S.mv t) = 2 →
    (∃ g, S.act t g ∧ S.Fresh t g ∧ S.K2Tgt t g ∧ ¬ S.ExhEntry t g) → S.K2Tgt t (S.mv t)
  canon : ∀ t, t < S.N → S.loc t (S.des t) = 2 → adj (S.des t) (S.mv t)
  cprime : ∀ t, t < S.N → S.loc t (S.des t) = 2 → S.Long t →
    (∀ z, S.act t z → z ≠ S.des t → S.Fresh t z) →
    S.JoinedExit t (S.mv t) (S.loc (t + 1) (S.mv t)) →
    ∀ c q, S.act t c → adj (S.des t) c → S.Fresh t c → q ≠ 2 → DegLe3At adj (S.loc t) q c →
      S.JoinedExit t c q

/-- **A walk**: a sequence of moves in which the vertex that moves is in the active component,
every partition is optimal, the left-out vertex just fails to fit where it is, the start vertex is
in a 3-part, and the rules are followed. -/
structure Walk (adj : V → V → Prop) extends Seq adj where
  mv_act : ∀ t, t < N → toSeq.act t (mv t)
  opt : ∀ t, t ≤ N → toSeq.OptimalAt t
  fits : ∀ t, t ≤ N → toSeq.FitsAt t
  start3 : loc 0 start ≠ 2
  rules : Rules toSeq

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

/-- **Partition.**  A critical counterexample has an optimal (3,3,2) partition with one vertex left
out, and that vertex can be put in a 3-part where it has exactly three neighbours: a walk of
length 0.  (Finiteness; the count 3 + 3 + 2 ≤ 9.) -/
theorem partition {n : Nat} {G : Graph n} (hG : CritCounter G) : ∃ W : Walk G.adj, W.N = 0 := by
  sorry

/-- **Structure (Lemma 4).**  In every partition of a walk the active component is a K4 of a 3-part
or an odd cycle of the bipartite part and a whole component; every vertex of it can be left out;
an active vertex has at most four neighbours in another 3-part; an unmoved vertex of a K4 that
sends into the bipartite part has two neighbours there.  In Lean: the walk has a `Hist`. -/
theorem structure_lemma {n : Nat} {G : Graph n} (hG : CritCounter G) (W : Walk G.adj) :
    ∃ H : Hist G.adj, Agrees W H := by
  sorry

/-- **Shuffle.**  If the active component has a vertex that has not moved, the rules name a move,
and the partition after the move is again optimal: there is a walk one move longer.  (A move is
never blocked: two consecutive active components that are joined give a K6 or a reducible
subgraph.) -/
theorem shuffle {n : Nat} {G : Graph n} (hG : CritCounter G) (R : Run G.adj) (x : Fin n)
    (hx : R.H.act R.H.N x) (hf : Fresh R.H R.H.N x) : ∃ W' : Walk G.adj, W'.N = R.W.N + 1 := by
  sorry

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
