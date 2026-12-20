/-
SCRATCH (not part of the library; compiled by `make bk-check`, one verdict per file).

Lemma 6(a) of Cranston–Rabern for a mathlib `SimpleGraph`, at eight colours:
parts P0, P1 coloured from `Fin 3`, part P2 from `Fin 2`, one uncoloured vertex u.
If {x1, x2, x3} is a triangle that is a whole component of G[P0] and u has at most
two neighbours in P0 outside it, then u ~ x3 (and by symmetry u ~ x1, x2), because
otherwise G is 8-colourable.

Everything is transported from the core-Lean lemma in
`Literature/Coloring/CranstonRabern_PartitionColoringLemmas`. Written without a
mathlib toolchain at hand: this file's first compile is the relay's.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas.Statements

namespace Konigsberg.Scratch.Lemma6aSimpleGraph

open SimpleGraph
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

variable {V : Type} (G : SimpleGraph V)

/-- A vertex colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2` is an 8-colouring. -/
theorem colorable_eight_of_sum
    (c : V → Sum (Fin 3) (Sum (Fin 3) (Fin 2)))
    (hc : ∀ a b, G.Adj a b → c a ≠ c b) : G.Colorable 8 := by
  have h := (Coloring.mk c (fun {a b} hab => hc a b hab)).colorable
  simpa using h

/-- Lemma 6(a) for a `SimpleGraph` that is not 8-colourable. -/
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
  lemma_6a G.Adj (fun _ _ h => h.symm) (fun _ => G.irrefl) P0 P1 P2 u cover
    c0 h0 c1 h1 c2 h2 x1 x2 x3 y y' hx1 hx2 hx3 h12 h13 h23 hcomp hu hout
    (fun ⟨c, hc⟩ => hχ (colorable_eight_of_sum G c hc))

end Konigsberg.Scratch.Lemma6aSimpleGraph
