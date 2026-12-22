import Mathlib

/-!
# Least divisions: the own-degree bound and the clique lemma

Self-contained (Mathlib only).  `G` is a finite graph, `s : V → Bool` a division of the vertices into
two sides, and `r : Bool → ℕ` gives each side a number of colours.  For a vertex `u`

* `own G s u` is the number of neighbours of `u` on its own side,
* `oth G s u` the number on the other side,

and `cost G r s = ∑ u, (own G s u + 2 * r (!s u))`.  This is twice the quantity
`e(V₁) - r₁|V₁| + e(V₂) - r₂|V₂|` of Rabern's partition theorem (arXiv 1202.5855, Theorem 2.1), plus the
constant `2 (r₁ + r₂) |V|`.  A division is `Least` when no division has smaller cost; for `r₁ = r₂` this
means: fewest edges inside the two sides.

Results, for `r true + r false = 8` and all degrees at most 9:

* `cost_swap`: the exact change of the cost when one vertex changes sides (any `r`, any graph);
* `own_le`: in a least division every vertex has at most `r (s u)` neighbours on its own side;
* `cross_degree`: two adjacent vertices on different sides, each with a full own side, have degree 9;
* `cross_adj` (**the clique lemma**): if `v` has a full own side, then any two neighbours of `v` on the
  other side that also have a full own side are adjacent.

With `r = (4, 4)` this is the setting of the two-sides route, with `r = (7, 1)` the setting of the
largest-clique route (`docs/TOWARD_BK9.md` §47 in bkdb).
-/

namespace BK9.Cut

open Finset

theorem bool_ne_not : ∀ a b : Bool, b ≠ a → b = !a := by
  intro a b
  cases a <;> cases b <;> decide

theorem bool_not_not : ∀ b : Bool, (!!b) = b := by
  intro b
  cases b <;> rfl

theorem bool_not_ne : ∀ b : Bool, (!b) ≠ b := by
  intro b
  cases b <;> decide

theorem bool_eq_not_iff : ∀ a b : Bool, a = (!b) ↔ a ≠ b := by
  intro a b
  cases a <;> cases b <;> decide

section Generic

variable {V : Type} [DecidableEq V]

/-- Move `u` to the other side. -/
def swapSide (s : V → Bool) (u x : V) : Bool := if x = u then !s u else s x

theorem swapSide_ne (s : V → Bool) {u x : V} (h : x ≠ u) : swapSide s u x = s x := by
  show (if x = u then !s u else s x) = s x
  rw [if_neg h]

theorem swapSide_self (s : V → Bool) (u : V) : swapSide s u u = !s u := by
  show (if u = u then !s u else s u) = !s u
  rw [if_pos rfl]

/-- Two predicates that agree on `N` away from `u`, with `u ∉ N`, select equally many elements. -/
theorem card_filter_same {N : Finset V} {u : V} {p q : V → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ y ∈ N, y ≠ u → (p y ↔ q y)) (hu : u ∉ N) : (N.filter p).card = (N.filter q).card := by
  have e : N.filter p = N.filter q := by
    apply Finset.filter_congr
    intro y hy
    exact h y hy (fun hyu => hu (hyu ▸ hy))
  rw [e]

/-- Two predicates that agree on `N` away from `u ∈ N`, where `p u` holds and `q u` fails. -/
theorem card_filter_gain {N : Finset V} {u : V} {p q : V → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ y ∈ N, y ≠ u → (p y ↔ q y)) (hu : u ∈ N) (hp : p u) (hq : ¬ q u) :
    (N.filter p).card = (N.filter q).card + 1 := by
  have e : N.filter q = (N.filter p).erase u := by
    ext y
    constructor
    · intro hy
      have hy' := mem_filter.mp hy
      have hyu : y ≠ u := fun e => hq (e ▸ hy'.2)
      exact mem_erase.mpr ⟨hyu, mem_filter.mpr ⟨hy'.1, (h y hy'.1 hyu).mpr hy'.2⟩⟩
    · intro hy
      have hy' := mem_erase.mp hy
      have hy'' := mem_filter.mp hy'.2
      exact mem_filter.mpr ⟨hy''.1, (h y hy''.1 hy'.1).mp hy''.2⟩
  have m : u ∈ N.filter p := mem_filter.mpr ⟨hu, hp⟩
  have c := card_erase_of_mem m
  have pos : 0 < (N.filter p).card := card_pos.mpr ⟨u, m⟩
  rw [e]
  omega

end Generic

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `u` on its own side. -/
def own (s : V → Bool) (u : V) : ℕ := ((G.neighborFinset u).filter fun x => s x = s u).card

/-- Neighbours of `u` on the other side. -/
def oth (s : V → Bool) (u : V) : ℕ := ((G.neighborFinset u).filter fun x => s x ≠ s u).card

theorem own_add_oth (s : V → Bool) (u : V) : own G s u + oth G s u = G.degree u := by
  have hdisj : Disjoint ((G.neighborFinset u).filter fun x => s x = s u)
      ((G.neighborFinset u).filter fun x => s x ≠ s u) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hunion : ((G.neighborFinset u).filter fun x => s x = s u) ∪
      ((G.neighborFinset u).filter fun x => s x ≠ s u) = G.neighborFinset u := by
    ext x
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro h
      by_cases hx : s x = s u
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨h, hx⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨h, hx⟩))
  have hc := card_union_of_disjoint hdisj
  rw [hunion, SimpleGraph.card_neighborFinset_eq_degree] at hc
  show ((G.neighborFinset u).filter fun x => s x = s u).card
      + ((G.neighborFinset u).filter fun x => s x ≠ s u).card = G.degree u
  omega

/-- After `u` changes sides, its own-side neighbours are its former other-side neighbours. -/
theorem own_swap_self (s : V → Bool) (u : V) : own G (swapSide s u) u = oth G s u := by
  have e : ((G.neighborFinset u).filter fun x => swapSide s u x = swapSide s u u)
      = (G.neighborFinset u).filter fun x => s x ≠ s u := by
    apply Finset.filter_congr
    intro y hy
    have hadj : G.Adj u y := by
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact hy
    have hyu : y ≠ u := fun h => G.ne_of_adj hadj h.symm
    show swapSide s u y = swapSide s u u ↔ s y ≠ s u
    rw [swapSide_ne s hyu, swapSide_self]
    exact bool_eq_not_iff (s y) (s u)
  show ((G.neighborFinset u).filter fun x => swapSide s u x = swapSide s u u).card
      = ((G.neighborFinset u).filter fun x => s x ≠ s u).card
  rw [e]

/-- A vertex not adjacent to `u` keeps its own-side count when `u` changes sides. -/
theorem own_same (s : V → Bool) {u x : V} (hxu : x ≠ u) (ha : ¬ G.Adj x u) :
    own G (swapSide s u) x = own G s x := by
  show ((G.neighborFinset x).filter fun y => swapSide s u y = swapSide s u x).card
      = ((G.neighborFinset x).filter fun y => s y = s x).card
  apply card_filter_same (u := u)
  · intro y _ hy
    show swapSide s u y = swapSide s u x ↔ s y = s x
    rw [swapSide_ne s hy, swapSide_ne s hxu]
  · intro hmem
    rw [SimpleGraph.mem_neighborFinset] at hmem
    exact ha hmem

/-- A neighbour of `u` on the other side gains one own-side neighbour when `u` changes sides. -/
theorem own_gain (s : V → Bool) {u x : V} (hxu : x ≠ u) (ha : G.Adj x u) (hs : s x ≠ s u) :
    own G (swapSide s u) x = own G s x + 1 := by
  show ((G.neighborFinset x).filter fun y => swapSide s u y = swapSide s u x).card
      = ((G.neighborFinset x).filter fun y => s y = s x).card + 1
  apply card_filter_gain (u := u)
  · intro y _ hy
    show swapSide s u y = swapSide s u x ↔ s y = s x
    rw [swapSide_ne s hy, swapSide_ne s hxu]
  · rw [SimpleGraph.mem_neighborFinset]
    exact ha
  · show swapSide s u u = swapSide s u x
    rw [swapSide_self, swapSide_ne s hxu]
    exact (bool_ne_not (s u) (s x) hs).symm
  · show ¬ (s u = s x)
    exact fun h => hs h.symm

/-- A neighbour of `u` on the same side loses one own-side neighbour when `u` changes sides. -/
theorem own_loss (s : V → Bool) {u x : V} (hxu : x ≠ u) (ha : G.Adj x u) (hs : s x = s u) :
    own G (swapSide s u) x + 1 = own G s x := by
  show ((G.neighborFinset x).filter fun y => swapSide s u y = swapSide s u x).card + 1
      = ((G.neighborFinset x).filter fun y => s y = s x).card
  symm
  apply card_filter_gain (u := u)
  · intro y _ hy
    show s y = s x ↔ swapSide s u y = swapSide s u x
    rw [swapSide_ne s hy, swapSide_ne s hxu]
  · rw [SimpleGraph.mem_neighborFinset]
    exact ha
  · show s u = s x
    exact hs.symm
  · show ¬ (swapSide s u u = swapSide s u x)
    rw [swapSide_self, swapSide_ne s hxu, hs]
    exact bool_not_ne (s u)

/-- Twice Rabern's quantity `Σ (e(V_i) - r_i |V_i|)`, up to a constant. -/
def cost (r : Bool → ℕ) (s : V → Bool) : ℕ := ∑ x, (own G s x + 2 * r (!s x))

/-- **The change of the cost when one vertex changes sides.** -/
theorem cost_swap (r : Bool → ℕ) (s : V → Bool) (u : V) :
    cost G r (swapSide s u) + 2 * own G s u + 2 * r (!s u)
      = cost G r s + 2 * oth G s u + 2 * r (s u) := by
  have e1 : (own G (swapSide s u) u + 2 * r (!swapSide s u u))
      + ∑ x ∈ univ.erase u, (own G (swapSide s u) x + 2 * r (!swapSide s u x))
      = ∑ x, (own G (swapSide s u) x + 2 * r (!swapSide s u x)) :=
    Finset.add_sum_erase univ (fun x => own G (swapSide s u) x + 2 * r (!swapSide s u x)) (mem_univ u)
  have e0 : (own G s u + 2 * r (!s u)) + ∑ x ∈ univ.erase u, (own G s x + 2 * r (!s x))
      = ∑ x, (own G s x + 2 * r (!s x)) :=
    Finset.add_sum_erase univ (fun x => own G s x + 2 * r (!s x)) (mem_univ u)
  have hpt : ∀ x ∈ univ.erase u,
      (own G (swapSide s u) x + 2 * r (!swapSide s u x)) + (if G.Adj u x ∧ s x = s u then 1 else 0)
        = (own G s x + 2 * r (!s x)) + (if G.Adj u x ∧ s x ≠ s u then 1 else 0) := by
    intro x hx
    have hxu : x ≠ u := (mem_erase.mp hx).1
    rw [swapSide_ne s hxu]
    by_cases ha : G.Adj u x
    · by_cases hs : s x = s u
      · have p1 : G.Adj u x ∧ s x = s u := ⟨ha, hs⟩
        have n1 : ¬ (G.Adj u x ∧ s x ≠ s u) := fun h => h.2 hs
        rw [if_pos p1, if_neg n1]
        have := own_loss G s hxu ha.symm hs
        omega
      · have n1 : ¬ (G.Adj u x ∧ s x = s u) := fun h => hs h.2
        have p1 : G.Adj u x ∧ s x ≠ s u := ⟨ha, hs⟩
        rw [if_neg n1, if_pos p1]
        have := own_gain G s hxu ha.symm hs
        omega
    · have n1 : ¬ (G.Adj u x ∧ s x = s u) := fun h => ha h.1
      have n2 : ¬ (G.Adj u x ∧ s x ≠ s u) := fun h => ha h.1
      rw [if_neg n1, if_neg n2]
      have := own_same G s hxu (fun h => ha h.symm)
      omega
  have hsum : ∑ x ∈ univ.erase u,
        ((own G (swapSide s u) x + 2 * r (!swapSide s u x)) + (if G.Adj u x ∧ s x = s u then 1 else 0))
      = ∑ x ∈ univ.erase u,
        ((own G s x + 2 * r (!s x)) + (if G.Adj u x ∧ s x ≠ s u then 1 else 0)) :=
    Finset.sum_congr rfl hpt
  have hL : ∑ x ∈ univ.erase u,
        ((own G (swapSide s u) x + 2 * r (!swapSide s u x)) + (if G.Adj u x ∧ s x = s u then 1 else 0))
      = ∑ x ∈ univ.erase u, (own G (swapSide s u) x + 2 * r (!swapSide s u x))
        + ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x = s u then 1 else 0) :=
    Finset.sum_add_distrib
  have hR : ∑ x ∈ univ.erase u,
        ((own G s x + 2 * r (!s x)) + (if G.Adj u x ∧ s x ≠ s u then 1 else 0))
      = ∑ x ∈ univ.erase u, (own G s x + 2 * r (!s x))
        + ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x ≠ s u then 1 else 0) :=
    Finset.sum_add_distrib
  -- the two indicator sums count the neighbours of `u` on its side and on the other side
  have hca : ((univ.erase u).filter fun x => G.Adj u x ∧ s x = s u).card
      = ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x = s u then 1 else 0) := by
    first
      | rw [Finset.card_filter]
      | simp [Finset.card_filter]
      | rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hcb : ((univ.erase u).filter fun x => G.Adj u x ∧ s x ≠ s u).card
      = ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x ≠ s u then 1 else 0) := by
    first
      | rw [Finset.card_filter]
      | simp [Finset.card_filter]
      | rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsa : ((univ.erase u).filter fun x => G.Adj u x ∧ s x = s u)
      = (G.neighborFinset u).filter fun x => s x = s u := by
    ext x
    constructor
    · intro h
      have h2 := (mem_filter.mp h).2
      have hm : x ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        exact h2.1
      exact mem_filter.mpr ⟨hm, h2.2⟩
    · intro h
      have h1 := mem_filter.mp h
      have hadj : G.Adj u x := by
        have h3 := h1.1
        rw [SimpleGraph.mem_neighborFinset] at h3
        exact h3
      have hxu : x ≠ u := fun hxu => G.ne_of_adj hadj hxu.symm
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, mem_univ x⟩, hadj, h1.2⟩
  have hsb : ((univ.erase u).filter fun x => G.Adj u x ∧ s x ≠ s u)
      = (G.neighborFinset u).filter fun x => s x ≠ s u := by
    ext x
    constructor
    · intro h
      have h2 := (mem_filter.mp h).2
      have hm : x ∈ G.neighborFinset u := by
        rw [SimpleGraph.mem_neighborFinset]
        exact h2.1
      exact mem_filter.mpr ⟨hm, h2.2⟩
    · intro h
      have h1 := mem_filter.mp h
      have hadj : G.Adj u x := by
        have h3 := h1.1
        rw [SimpleGraph.mem_neighborFinset] at h3
        exact h3
      have hxu : x ≠ u := fun hxu => G.ne_of_adj hadj hxu.symm
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, mem_univ x⟩, hadj, h1.2⟩
  have ha : ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x = s u then 1 else 0)
      = ((G.neighborFinset u).filter fun x => s x = s u).card := by
    rw [← hca, hsa]
  have hb : ∑ x ∈ univ.erase u, (if G.Adj u x ∧ s x ≠ s u then 1 else 0)
      = ((G.neighborFinset u).filter fun x => s x ≠ s u).card := by
    rw [← hcb, hsb]
  have ho : own G s u = ((G.neighborFinset u).filter fun x => s x = s u).card := rfl
  have hot : oth G s u = ((G.neighborFinset u).filter fun x => s x ≠ s u).card := rfl
  have hu1 : own G (swapSide s u) u = oth G s u := own_swap_self G s u
  have hu2 : r (!swapSide s u u) = r (s u) := by
    rw [swapSide_self, bool_not_not]
  have hc1 : cost G r (swapSide s u)
      = ∑ x, (own G (swapSide s u) x + 2 * r (!swapSide s u x)) := rfl
  have hc0 : cost G r s = ∑ x, (own G s x + 2 * r (!s x)) := rfl
  omega

/-- A least division: no division has smaller cost. -/
def Least (r : Bool → ℕ) (s : V → Bool) : Prop := ∀ s' : V → Bool, cost G r s ≤ cost G r s'

theorem budget (r : Bool → ℕ) (hr : r true + r false = 8) (b : Bool) : r b + r (!b) = 8 := by
  cases b
  · show r false + r true = 8
    omega
  · show r true + r false = 8
    exact hr

/-- **Own-degree bound.**  In a least division with eight colours in all and degrees at most 9, every
vertex has at most as many neighbours on its own side as that side has colours. -/
theorem own_le (r : Bool → ℕ) (hr : r true + r false = 8) (hdeg : ∀ v, G.degree v ≤ 9)
    {s : V → Bool} (h : Least G r s) (u : V) : own G s u ≤ r (s u) := by
  have hf := cost_swap G r s u
  have hl := h (swapSide s u)
  have hd := own_add_oth G s u
  have h9 := hdeg u
  have h8 := budget r hr (s u)
  omega

/-- Two adjacent vertices on different sides, each with a full own side, have degree 9. -/
theorem cross_degree (r : Bool → ℕ) (hr : r true + r false = 8) (hdeg : ∀ v, G.degree v ≤ 9)
    {s : V → Bool} (h : Least G r s) {v p : V} (hvp : G.Adj v p) (hs : s p ≠ s v)
    (hv : own G s v = r (s v)) (hp : own G s p = r (s p)) : G.degree p = 9 := by
  have hne : v ≠ p := G.ne_of_adj hvp
  have f1 := cost_swap G r s p
  have f2 := cost_swap G r (swapSide s p) v
  have hl := h (swapSide (swapSide s p) v)
  have a1 : swapSide s p v = s v := swapSide_ne s hne
  rw [a1] at f2
  have g1 : own G (swapSide s p) v = own G s v + 1 := own_gain G s hne hvp (fun h' => hs h'.symm)
  have d1 := own_add_oth G s v
  have d2 := own_add_oth G (swapSide s p) v
  have d3 := own_add_oth G s p
  have hsp : s p = !s v := bool_ne_not (s v) (s p) hs
  have e1 : r (s p) = r (!s v) := by rw [hsp]
  have e2 : r (!s p) = r (s v) := by rw [hsp, bool_not_not]
  have h8 := budget r hr (s v)
  have h9v := hdeg v
  have h9p := hdeg p
  omega

/-- **The clique lemma.**  In a least division with eight colours in all and degrees at most 9, let `v`
have a full own side.  Then any two neighbours of `v` on the other side that also have a full own side
are adjacent. -/
theorem cross_adj (r : Bool → ℕ) (hr : r true + r false = 8) (hdeg : ∀ v, G.degree v ≤ 9)
    {s : V → Bool} (h : Least G r s) {v p w : V} (hvp : G.Adj v p) (hvw : G.Adj v w) (hpw : p ≠ w)
    (hsp : s p ≠ s v) (hsw : s w ≠ s v) (hv : own G s v = r (s v)) (hp : own G s p = r (s p))
    (hw : own G s w = r (s w)) : G.Adj p w := by
  by_contra hadj
  have hpv : p ≠ v := (G.ne_of_adj hvp).symm
  have hwv : w ≠ v := (G.ne_of_adj hvw).symm
  have hwp : w ≠ p := fun h' => hpw h'.symm
  have f1 := cost_swap G r s v
  have f2 := cost_swap G r (swapSide s v) p
  have f3 := cost_swap G r (swapSide (swapSide s v) p) w
  have hl := h (swapSide (swapSide (swapSide s v) p) w)
  have a1 : swapSide s v p = s p := swapSide_ne s hpv
  have a2 : swapSide s v w = s w := swapSide_ne s hwv
  have a3 : swapSide (swapSide s v) p w = swapSide s v w := swapSide_ne (swapSide s v) hwp
  rw [a1] at f2
  rw [a3, a2] at f3
  have g1 : own G (swapSide s v) p = own G s p + 1 := own_gain G s hpv hvp.symm hsp
  have g2 : own G (swapSide s v) w = own G s w + 1 := own_gain G s hwv hvw.symm hsw
  have g3 : own G (swapSide (swapSide s v) p) w = own G (swapSide s v) w :=
    own_same G (swapSide s v) hwp (fun h' => hadj h'.symm)
  have d1 := own_add_oth G s v
  have d2 := own_add_oth G (swapSide s v) p
  have d3 := own_add_oth G (swapSide (swapSide s v) p) w
  have hspb : s p = !s v := bool_ne_not (s v) (s p) hsp
  have hswb : s w = !s v := bool_ne_not (s v) (s w) hsw
  have e1 : r (s p) = r (!s v) := by rw [hspb]
  have e2 : r (!s p) = r (s v) := by rw [hspb, bool_not_not]
  have e3 : r (s w) = r (!s v) := by rw [hswb]
  have e4 : r (!s w) = r (s v) := by rw [hswb, bool_not_not]
  have h8 := budget r hr (s v)
  have h9v := hdeg v
  have h9p := hdeg p
  have h9w := hdeg w
  omega

end Graph

end BK9.Cut
