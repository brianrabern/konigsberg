/-
SCRATCH (not part of the library; compiled by itself, one verdict for the file).

First mathlib layer for the (3,3,2) Mozhan-partition argument at Δ = 9:

  1. an 8-colouring from a colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2`;
  2. Lemma 6(a) of Cranston–Rabern for a `SimpleGraph` that is not 8-colourable,
     transported from the core-Lean lemma in
     `Literature/Coloring/CranstonRabern_PartitionColoringLemmas`;
  3. the partition structure `MPart` (parts `P0`, `P1` 3-colourable, `Pb`
     bipartite, one uncoloured vertex `u`), the potential (size of `Pb` first,
     then edges inside parts) and `IsMin`;
  4. Lemma 6(a) for an `MPart`.

Nothing here uses minimality yet. Lemma 4 (which does, and needs Brooks'
theorem for Δ ≤ 3) is not stated: its statement has to be read against the
paper first. Written without a mathlib toolchain at hand.
-/
import Mathlib.Combinatorics.SimpleGraph.Clique
import Konigsberg.Areas.Coloring.Basic
import Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas.Statements

namespace Konigsberg.Scratch.Mozhan

open SimpleGraph
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

section Bridge

variable {V : Type} (G : SimpleGraph V)

/-- A vertex colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2` is an 8-colouring. -/
theorem colorable_eight_of_sum
    (c : V → Sum (Fin 3) (Sum (Fin 3) (Fin 2)))
    (hc : ∀ a b, G.Adj a b → c a ≠ c b) : G.Colorable 8 := by
  have C : G.Coloring (Sum (Fin 3) (Sum (Fin 3) (Fin 2))) := by
    refine SimpleGraph.Coloring.mk c ?_
    intro a b hab
    exact hc a b hab
  have h := C.colorable
  simpa [Fintype.card_sum, Fintype.card_fin] using h

/-- Lemma 6(a) for a `SimpleGraph` that is not 8-colourable. `{x1, x2, x3}` is a
triangle that is a whole component of `G[P0]`; `u` has at most the neighbours
`y`, `y'` in `P0` outside it. Then `u ~ x3`. -/
theorem lemma_6a_simpleGraph (hχ : ¬ G.Colorable 8)
    (P0 P1 P2 : V → Prop) (u : V) (cover : ∀ z, z = u ∨ P0 z ∨ P1 z ∨ P2 z)
    (c0 : V → Fin 3) (h0 : ∀ x y, P0 x → P0 y → G.Adj x y → c0 x ≠ c0 y)
    (c1 : V → Fin 3) (h1 : ∀ x y, P1 x → P1 y → G.Adj x y → c1 x ≠ c1 y)
    (c2 : V → Fin 2) (h2 : ∀ x y, P2 x → P2 y → G.Adj x y → c2 x ≠ c2 y)
    (x1 x2 x3 y y' : V)
    (hx1 : P0 x1) (hx2 : P0 x2) (hx3 : P0 x3)
    (h12 : G.Adj x1 x2) (h13 : G.Adj x1 x3) (h23 : G.Adj x2 x3)
    (hcomp : ∀ z w, P0 z → P0 w → (z = x1 ∨ z = x2 ∨ z = x3) →
      ¬ (w = x1 ∨ w = x2 ∨ w = x3) → ¬ G.Adj z w)
    (hu : ¬ P0 u)
    (hout : ∀ z, P0 z → ¬ (z = x1 ∨ z = x2 ∨ z = x3) → G.Adj u z → z = y ∨ z = y') :
    G.Adj u x3 :=
  lemma_6a G.Adj (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x) P0 P1 P2 u cover
    c0 h0 c1 h1 c2 h2 x1 x2 x3 y y' hx1 hx2 hx3 h12 h13 h23 hcomp hu hout
    (fun ⟨c, hc⟩ => hχ (colorable_eight_of_sum G c hc))

end Bridge

section Partition

variable {V : Type} (G : SimpleGraph V)

/-- `S` induces a `k`-colourable subgraph of `G`. -/
def PartColorable (S : Finset V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, ∀ x y, x ∈ S → y ∈ S → G.Adj x y → c x ≠ c y

/-- A (3,3,2) partition of `G - u`: `P0`, `P1` induce 3-colourable graphs, `Pb`
a bipartite one, and `u` is the one vertex left uncoloured. -/
structure MPart where
  u : V
  P0 : Finset V
  P1 : Finset V
  Pb : Finset V
  cover : ∀ v, v = u ∨ v ∈ P0 ∨ v ∈ P1 ∨ v ∈ Pb
  u_notMem_P0 : u ∉ P0
  u_notMem_P1 : u ∉ P1
  u_notMem_Pb : u ∉ Pb
  disjoint_P0_P1 : Disjoint P0 P1
  disjoint_P0_Pb : Disjoint P0 Pb
  disjoint_P1_Pb : Disjoint P1 Pb
  col0 : PartColorable G P0 3
  col1 : PartColorable G P1 3
  colb : PartColorable G Pb 2

variable {G}

/-- Lemma 6(a) at a triangle component of `P0` of a partition. -/
theorem MPart.adj_of_triangle_component (hχ : ¬ G.Colorable 8) (p : MPart G)
    (x1 x2 x3 y y' : V)
    (hx1 : x1 ∈ p.P0) (hx2 : x2 ∈ p.P0) (hx3 : x3 ∈ p.P0)
    (h12 : G.Adj x1 x2) (h13 : G.Adj x1 x3) (h23 : G.Adj x2 x3)
    (hcomp : ∀ z w, z ∈ p.P0 → w ∈ p.P0 → (z = x1 ∨ z = x2 ∨ z = x3) →
      ¬ (w = x1 ∨ w = x2 ∨ w = x3) → ¬ G.Adj z w)
    (hout : ∀ z, z ∈ p.P0 → ¬ (z = x1 ∨ z = x2 ∨ z = x3) → G.Adj p.u z →
      z = y ∨ z = y') :
    G.Adj p.u x3 := by
  obtain ⟨c0, h0⟩ := p.col0
  obtain ⟨c1, h1⟩ := p.col1
  obtain ⟨c2, h2⟩ := p.colb
  exact lemma_6a_simpleGraph G hχ (fun z => z ∈ p.P0) (fun z => z ∈ p.P1)
    (fun z => z ∈ p.Pb) p.u p.cover c0 h0 c1 h1 c2 h2 x1 x2 x3 y y'
    hx1 hx2 hx3 h12 h13 h23 hcomp p.u_notMem_P0 hout

end Partition

section Potential

/-- Ordered adjacent pairs inside `S`: twice the number of edges of `G[S]`. -/
def inside {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun e => G.Adj e.1 e.2)).card

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- σ: edges inside the three parts (each counted twice). -/
def MPart.sigma (p : MPart G) : ℕ :=
  inside G p.P0 + inside G p.P1 + inside G p.Pb

/-- Size-first minimum: `|Pb|` is maximum, and σ is minimum among the partitions
with that `|Pb|`. -/
def MPart.IsMin (p : MPart G) : Prop :=
  ∀ q : MPart G, q.Pb.card ≤ p.Pb.card ∧ (q.Pb.card = p.Pb.card → p.sigma ≤ q.sigma)

/-- A finite graph with a partition has a size-first minimum one. (Statement only.) -/
theorem exists_isMin [Fintype V] (h : Nonempty (MPart G)) : ∃ p : MPart G, p.IsMin := by
  sorry

end Potential

end Konigsberg.Scratch.Mozhan
