import FractionalGap
import BorodinKostochka
import AllDegrees
import SmallCliquesOre
import Consequences

/-! Audit of the pruned package: the three final statements, spelled out in Mathlib's terms,
and the axioms they depend on. -/

example : BK9.Statement := BK9.borodin_kostochka_nine

example (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (hd : ∀ v, _root_.SimpleGraph.degree G v ≤ 9) (hk : _root_.SimpleGraph.CliqueFree G 9) :
    _root_.SimpleGraph.Colorable G 8 :=
  BK9.borodin_kostochka_nine V G hd hk

example {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hd : ∀ v, (G.neighborSet v).ncard ≤ 9) (hk : _root_.SimpleGraph.CliqueFree G 9) :
    _root_.SimpleGraph.Colorable G 8 :=
  BK9.borodin_kostochka_nine_finite G hd hk

example {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hd : G.maxDegree = 9) (hχ : 9 ≤ G.chromaticNumber) :
    ∃ s, _root_.SimpleGraph.IsNClique G 9 s :=
  BK9.nine_clique_of_chromaticNumber G hd.le hχ

#print axioms BK9.borodin_kostochka_nine
#print axioms BK9.borodin_kostochka_nine_finite
#print axioms BK9.nine_clique_of_chromaticNumber
#print axioms BK9.V3.CriticalOn.density_bound
#print axioms BK9.V3.Static.impossible
#print axioms BK9.V3.Partition.MovingSystem.exists_of_minimum
#print axioms BK9.V3.Slots.MovingFamily.impossible

-- The step to every maximum degree at least nine, conditional on the hitting lemma.
#check @BK9.borodin_kostochka_of_hitting
#print axioms BK9.Bridge.bridge'
#print axioms BK9.borodin_kostochka_of_hitting

-- The conjecture for every maximum degree at least nine, with no hypothesis.
example (k : ℕ) (hk : 9 ≤ k) (V : Type) [Fintype V] [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel (_root_.SimpleGraph.Adj G)]
    (hd : ∀ v, _root_.SimpleGraph.degree G v ≤ k) (hf : _root_.SimpleGraph.CliqueFree G k) :
    _root_.SimpleGraph.Colorable G (k - 1) :=
  BK9.borodin_kostochka k hk V G hd hf
#print axioms BK9.Transversal.independent_transversal
#print axioms BK9.Hit.hitting
#print axioms BK9.borodin_kostochka
#print axioms BK9.clique_of_chromaticNumber_ge_maxDegree
#check @BK9.clique_of_chromaticNumber_ge_maxDegree

-- Small cliques of highs: the colouring theorem (Mathlib only) and its consequence for critical graphs.
#print axioms BK9.SmallCliques.four_colourable
#print axioms BK9.V3.CriticalOn.ore_of_small_high_cliques
#check @BK9.V3.CriticalOn.ore_of_small_high_cliques

#check @BK9.colour_class_iff
#print axioms BK9.colour_class_iff
#print axioms BK9.monochromatic_extension

-- Positive at gap one, explicit counterexamples at every larger gap.
#check @BK9.WeightedGap.weighted_iff
#check @BK9.WeightedGap.fractional_iff
#check @BK9.WeightedGap.ceiling_iff
#print axioms BK9.WeightedGap.weighted_iff
#print axioms BK9.WeightedGap.fractional_iff
#print axioms BK9.WeightedGap.ceiling_iff
#print axioms BK9.WeightedGap.obstruction
#print axioms BK9.WeightedGap.regular_obstruction

example (c : ℝ) : BK9.WeightedGap.Cover (BK9.WeightedGap.exampleGraph 15 2) c ↔
    27 / 2 ≤ c := by
  rw [(BK9.WeightedGap.obstruction (D := 15) (g := 2) le_rfl le_rfl).2.2.2.2.2]
  norm_num

-- Consequences (Consequences.lean, Sharp.lean, BrooksLean)
#print axioms BK9.Consequences.chromaticNumber_le_max
#print axioms BK9.Consequences.exists_clique_maxDegree_sub_three
#print axioms BK9.Consequences.exists_triangle_joined_to_six
#print axioms BK9.Consequences.reed_bound
#print axioms BK9.Consequences.brooks_and_borodin_kostochka
#print axioms BK9.Sharp.eight_fails
#print axioms SimpleGraph.brooks
