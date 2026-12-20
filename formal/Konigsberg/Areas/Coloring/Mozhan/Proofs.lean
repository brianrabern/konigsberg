/-
Areas/Coloring/Mozhan — the mathlib side.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.

* `dfin_of_finite`           a finite type is Dedekind finite in the sense of `DFin`.
* `colorable_eight_of_sum`   a colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2` is an 8-colouring.
* `lemma_6a_simpleGraph`     Lemma 6(a) of Cranston–Rabern for a `SimpleGraph` that is not
                             8-colourable, from the core-Lean lemma.
* `simpleGraph_pb_nbrs_two_0`, `simpleGraph_nbr_le_two_0`
                             two of the minimality facts of `Exchange.lean` for a finite
                             `SimpleGraph`, as a check that the interface is usable.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Clique
import Konigsberg.Areas.Coloring.Basic
import Konigsberg.Areas.Coloring.Mozhan.Exchange

namespace Konigsberg.Areas.Coloring.Mozhan

open SimpleGraph
open Konigsberg.Literature.Coloring.CranstonRabern_PartitionColoringLemmas

/-- Every finite type is Dedekind finite in the sense of `DFin`. -/
theorem dfin_of_finite (α : Type) [Finite α] : DFin α := by
  intro A f hmaps hinj b hb
  have hF : Function.Injective
      (fun a : {a : α // A a} => (⟨f a.1, hmaps a.1 a.2⟩ : {a : α // A a})) := by
    intro a a' h
    exact Subtype.ext (hinj a.1 a'.1 a.2 a'.2 (congrArg Subtype.val h))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hF ⟨b, hb⟩
  exact ⟨a.1, a.2, congrArg Subtype.val ha⟩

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

/-- For a finite `SimpleGraph`: in a size-first minimum partition no vertex of `P0` has all
its neighbours in `Pb` equal to one vertex. -/
theorem simpleGraph_pb_nbrs_two_0 [Finite V]
    (p : Part G.Adj) (hmin : p.IsMin) (y a1 : V) (hy : p.P0 y)
    (hnb : ∀ z, p.Pb z → G.Adj y z → z = a1) : False :=
  pb_nbrs_two_0 p hmin (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x)
    (dfin_of_finite V) y a1 hy hnb

/-- For a finite `SimpleGraph`: in a size-first minimum partition, if the uncoloured vertex
has no neighbours in `P0` other than `x1, x2, x3`, then `x1` does not have three distinct
neighbours in `P0`. -/
theorem simpleGraph_nbr_le_two_0 [Finite V]
    (p : Part G.Adj) (hmin : p.IsMin) (x1 x2 x3 : V) (hx1 : p.P0 x1)
    (hu : ∀ z, p.P0 z → G.Adj p.u z → z = x1 ∨ z = x2 ∨ z = x3)
    (b1 b2 b3 : V) (hb1 : p.P0 b1) (hb2 : p.P0 b2) (hb3 : p.P0 b3)
    (a1 : G.Adj x1 b1) (a2 : G.Adj x1 b2) (a3 : G.Adj x1 b3)
    (d12 : b1 ≠ b2) (d13 : b1 ≠ b3) (d23 : b2 ≠ b3) : False :=
  nbr_le_two_0 p hmin (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x)
    (dfin_of_finite (V × V)) x1 x2 x3 hx1 hu b1 b2 b3 hb1 hb2 hb3 a1 a2 a3 d12 d13 d23

end Bridge

end Konigsberg.Areas.Coloring.Mozhan
