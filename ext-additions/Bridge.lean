import Mathlib

/-!
# From maximum degree nine to every maximum degree at least nine

* `BKat k`: every finite graph with all degrees at most `k` and no `k`-clique has a proper
  colouring with `k - 1` colours.  `BKat 9` is the statement `BK9.Statement`.
* `Hitting k`: every finite graph with all degrees at most `k + 1` and no `(k + 1)`-clique has an
  independent set that meets every `k`-clique.
* `step`: `BKat k` and `Hitting k` give `BKat (k + 1)`.
* `bridge`: `BKat 9` and `Hitting k` for all `k ≥ 9` give `BKat k` for all `k ≥ 9`.

`Hitting k` is a hypothesis here.  For `k ≥ 6` it is a special case of L. Rabern, *On hitting all
maximum cliques with an independent set*, J. Graph Theory 66 (2011) 32–37: a graph with
`ω ≥ (3/4)(Δ + 1)` has an independent set meeting every maximum clique.  (Kostochka proved the
lemma needed for this reduction in 1980; King later relaxed the bound to `ω > (2/3)(Δ + 1)`.)
-/

namespace BK9.Bridge

open Finset

/-- The Borodin–Kostochka statement at maximum degree at most `k`. -/
def BKat (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ k) → G.CliqueFree k → G.Colorable (k - 1)

/-- An independent set meeting every `k`-clique, in graphs of maximum degree at most `k + 1`
without a `(k + 1)`-clique. -/
def Hitting (k : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ k + 1) → G.CliqueFree (k + 1) →
    ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ Q : Finset V, G.IsNClique k Q → ∃ v ∈ Q, v ∈ I

/-- Every independent set extends to one that dominates all other vertices. -/
theorem exists_maximal {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    ∃ J : Finset V, I ⊆ J ∧ (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧
      ∀ w, w ∉ J → ∃ u ∈ J, G.Adj w u := by
  classical
  let S : Finset (Finset V) :=
    univ.filter fun J => I ⊆ J ∧ ∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v
  have hS : S.Nonempty := ⟨I, mem_filter.mpr ⟨mem_univ _, Subset.refl _, hI⟩⟩
  obtain ⟨J, hJ, hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨-, hIJ, hind⟩ := mem_filter.mp hJ
  refine ⟨J, hIJ, hind, ?_⟩
  intro w hw
  by_contra h
  have h' : ∀ u ∈ J, ¬ G.Adj w u := fun u hu a => h ⟨u, hu, a⟩
  have hJ' : insert w J ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, hIJ.trans (subset_insert _ _), ?_⟩
    intro u hu v hv
    rcases mem_insert.mp hu with rfl | hu1
    · rcases mem_insert.mp hv with rfl | hv1
      · exact fun a => G.ne_of_adj a rfl
      · exact h' v hv1
    · rcases mem_insert.mp hv with rfl | hv1
      · exact fun a => h' u hu1 a.symm
      · exact hind u hu1 v hv1
  have hle := hmax _ hJ'
  rw [card_insert_of_notMem hw] at hle
  omega

/-- One step: remove a dominating independent set that meets every `k`-clique. -/
theorem step (k : ℕ) (hk : 1 ≤ k) (h : BKat k) (hit : Hitting k) : BKat (k + 1) := by
  intro V _ _ G _ hdeg hfree
  obtain ⟨I, hI, hhit⟩ := hit V G hdeg hfree
  obtain ⟨J, hIJ, hJ, hdom⟩ := exists_maximal G I hI
  let G' : SimpleGraph {v : V // v ∉ J} := G.comap Subtype.val
  have hdeg' : ∀ w : {v : V // v ∉ J}, G'.degree w ≤ k := by
    intro w
    obtain ⟨u, huJ, hwu⟩ := hdom w.1 w.2
    have hsub : (G'.neighborFinset w).image Subtype.val ⊆ (G.neighborFinset w.1).erase u := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have hadj : G.Adj w.1 y.1 := (G'.mem_neighborFinset w y).mp hy
      refine mem_erase.mpr ⟨?_, (G.mem_neighborFinset w.1 y.1).mpr hadj⟩
      intro e
      exact y.2 (e ▸ huJ)
    have hc : (G'.neighborFinset w).card ≤ ((G.neighborFinset w.1).erase u).card :=
      calc (G'.neighborFinset w).card
          = ((G'.neighborFinset w).image Subtype.val).card :=
            (card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ _ := card_le_card hsub
    have hu : u ∈ G.neighborFinset w.1 := (G.mem_neighborFinset w.1 u).mpr hwu
    have h1 : ((G.neighborFinset w.1).erase u).card = (G.neighborFinset w.1).card - 1 :=
      card_erase_of_mem hu
    have h2 : (G.neighborFinset w.1).card ≤ k + 1 := hdeg w.1
    have h3 : 0 < (G.neighborFinset w.1).card := card_pos.mpr ⟨u, hu⟩
    show (G'.neighborFinset w).card ≤ k
    omega
  have hfree' : G'.CliqueFree k := by
    intro Q hQ
    have hQ' : G.IsNClique k (Q.image Subtype.val) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := mem_image.mp (mem_coe.mp ha)
        obtain ⟨b', hb', rfl⟩ := mem_image.mp (mem_coe.mp hb)
        exact hQ.isClique (mem_coe.mpr ha') (mem_coe.mpr hb')
          (fun e => hab (congrArg Subtype.val e))
      · rw [card_image_of_injective _ Subtype.val_injective]
        exact hQ.card_eq
    obtain ⟨v, hvQ, hvI⟩ := hhit _ hQ'
    obtain ⟨y, -, rfl⟩ := mem_image.mp hvQ
    exact y.2 (hIJ hvI)
  have hcol' : G'.Colorable (k - 1) := h _ G' hdeg' hfree'
  obtain ⟨C⟩ := hcol'
  let f : V → Option (Fin (k - 1)) := fun v => if hv : v ∈ J then none else some (C ⟨v, hv⟩)
  have hf : ∀ {a b : V}, G.Adj a b → f a ≠ f b := by
    intro a b hab
    by_cases ha : a ∈ J
    · by_cases hb : b ∈ J
      · exact absurd hab (hJ a ha b hb)
      · have ea : f a = none := dif_pos ha
        have eb : f b = some (C ⟨b, hb⟩) := dif_neg hb
        rw [ea, eb]
        exact (Option.some_ne_none _).symm
    · by_cases hb : b ∈ J
      · have ea : f a = some (C ⟨a, ha⟩) := dif_neg ha
        have eb : f b = none := dif_pos hb
        rw [ea, eb]
        exact Option.some_ne_none _
      · have ea : f a = some (C ⟨a, ha⟩) := dif_neg ha
        have eb : f b = some (C ⟨b, hb⟩) := dif_neg hb
        rw [ea, eb]
        intro e
        have hab' : G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
        exact C.valid hab' (Option.some.inj e)
  have hcol : G.Colorable (Fintype.card (Option (Fin (k - 1)))) :=
    (SimpleGraph.Coloring.mk f hf).colorable
  rw [Fintype.card_option, Fintype.card_fin] at hcol
  have e : k + 1 - 1 = k - 1 + 1 := by omega
  rw [e]
  exact hcol

/-- The statement at maximum degree nine, with the hitting lemma, gives the statement at every
maximum degree at least nine. -/
theorem bridge (h9 : BKat 9) (hit : ∀ k, 9 ≤ k → Hitting k) : ∀ k, 9 ≤ k → BKat k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h9
  | succ k hk ih => exact step k (by omega) ih (hit k hk)

/-- The same with the hypothesis at nine written out as in `BK9.Statement`. -/
theorem bridge' (h9 : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ 9) → G.CliqueFree 9 → G.Colorable 8)
    (hit : ∀ k, 9 ≤ k → Hitting k) (k : ℕ) (hk : 9 ≤ k)
    (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ k) (hfree : G.CliqueFree k) : G.Colorable (k - 1) :=
  bridge (fun V _ _ G _ hd hf => h9 V G hd hf) hit k hk V G hdeg hfree

end BK9.Bridge
