/-
Areas/Coloring/Mozhan — the mathlib side.

MACHINE-WRITTEN, KERNEL-CHECKED, STATEMENTS NOT YET READ BY A PERSON.

* `dfin_of_finite`           a finite type is Dedekind finite in the sense of `DFin`.
* `colorable_eight_of_sum`   a colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2` is an 8-colouring.
* `lemma_6a_simpleGraph`     Lemma 6(a) of Cranston–Rabern for a `SimpleGraph` that is not
                             8-colourable, from the core-Lean lemma.
* `noCol_of_not_colorable`   a `SimpleGraph` that is not 8-colourable satisfies `NoCol`.
* `not_cliqueFree_six_of_isK6`  six pairwise adjacent vertices: the graph is not `CliqueFree 6`.
* `lemma_S_simpleGraph`      Lemma S (the witness lemma) for a `SimpleGraph` that is not
                             8-colourable: the conclusion is `¬ G.CliqueFree 6`.
* `simpleGraph_pb_nbrs_two_0`, `simpleGraph_nbr_le_two_0`
                             two of the minimality facts of `Exchange.lean` for a finite
                             `SimpleGraph`, as a check that the interface is usable.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Clique
import Konigsberg.Areas.Coloring.Basic
import Konigsberg.Areas.Coloring.Mozhan.Exchange
import Konigsberg.Areas.Coloring.Mozhan.Witness
import Konigsberg.Areas.Coloring.Mozhan.History
import Konigsberg.Areas.Coloring.Mozhan.Sender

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

/-- A `SimpleGraph` that is not 8-colourable has no proper colouring by `Fin 3 ⊕ Fin 3 ⊕ Fin 2`. -/
theorem noCol_of_not_colorable (hχ : ¬ G.Colorable 8) :
    NoCol G.Adj (Sum (Fin 3) (Sum (Fin 3) (Fin 2))) :=
  fun ⟨c, hc⟩ => hχ (colorable_eight_of_sum G c hc)

/-- Six pairwise adjacent vertices: the graph is not `CliqueFree 6`. -/
theorem not_cliqueFree_six_of_isK6 {a b c d e f : V} (h : IsK6 G.Adj a b c d e f) :
    ¬ G.CliqueFree 6 := by
  classical
  obtain ⟨hab, hac, had, hae, haf, hbc, hbd, hbe, hbf, hcd, hce, hcf, hde, hdf, hef⟩ := h
  have h1 : G.IsNClique 1 ({f} : Finset V) := isNClique_singleton.2 rfl
  have h2 : G.IsNClique 2 ({e, f} : Finset V) := h1.insert (by
    intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact hef)
  have h3 : G.IsNClique 3 ({d, e, f} : Finset V) := h2.insert (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> subst hx <;> assumption)
  have h4 : G.IsNClique 4 ({c, d, e, f} : Finset V) := h3.insert (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx <;> subst hx <;> assumption)
  have h5 : G.IsNClique 5 ({b, c, d, e, f} : Finset V) := h4.insert (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx <;> subst hx <;> assumption)
  have h6 : G.IsNClique 6 ({a, b, c, d, e, f} : Finset V) := h5.insert (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx <;> subst hx <;> assumption)
  exact fun hfree => hfree _ h6

/-- **Lemma S (the witness lemma) for a `SimpleGraph` that is not 8-colourable.** See
`Witness.lean`, `lemma_S`, for the meaning of the vertices and the four views. The conclusion
is that `G` is not `CliqueFree 6`. The existence of the views is a hypothesis. -/
theorem lemma_S_simpleGraph (hχ : ¬ G.Colorable 8)
    (e v n g r w : V)
    (hen : G.Adj e n) (heg : G.Adj e g) (her : G.Adj e r)
    (hng : G.Adj n g) (hnr : G.Adj n r) (hgr : G.Adj g r)
    (hnw : G.Adj n w) (hgw : G.Adj g w) (hrw : G.Adj r w)
    (hev : G.Adj e v) (hnv : G.Adj n v)
    (A : View G.Adj (Fin 3) (Fin 3) (Fin 2) g) (y : V) (hA : A.IsEdgeComp e v)
    (hAdeg : ∀ z, A.P2 z → G.Adj g z → z = e ∨ z = y)
    (B : View G.Adj (Fin 3) (Fin 3) (Fin 2) v) (hB : B.IsClub n g r) (hBdeg : B.Deg0Le4)
    (Cv : View G.Adj (Fin 3) (Fin 3) (Fin 2) v) (hCv : Cv.IsClub g r w) (hCvdeg : Cv.Deg0Le4)
    (Ce : View G.Adj (Fin 3) (Fin 3) (Fin 2) e) (hCe : Ce.IsClub g r w) (hCedeg : Ce.Deg0Le4) :
    ¬ G.CliqueFree 6 :=
  not_cliqueFree_six_of_isK6 G
    (lemma_S (adj := G.Adj) (fun _ _ h => h.symm) (fun x => G.loopless.irrefl x)
      (noCol_of_not_colorable G hχ)
      (0 : Fin 2) (1 : Fin 2) (by decide) e v n g r w hen heg her hng hnr hgr hnw hgw hrw hev hnv
      A y hA hAdeg B hB hBdeg Cv hCv hCvdeg Ce hCe hCedeg)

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
