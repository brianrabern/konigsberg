# BK_DischargingClosure

## Informal statement
If every configuration in a finite set 𝒞 is reducible (absent from any D-critical
K_D-free graph — from `reducible_of_fChoosable`) and 𝒞 is unavoidable (every
D-critical K_D-free graph contains some C ∈ 𝒞), then there is no D-critical
K_D-free graph. Hence every graph with Δ = D and ω < D is (D−1)-colorable —
Borodin–Kostochka at D.

`reducible_and_unavoidable_imp_no_counterexample` is the discharging counterpart
of `BK.reducible_of_fChoosable`. `Meets G` abstracts “G contains some member of
𝒞”: reducibility gives `¬ Meets G` on any D-critical K_D-free G, unavoidability
gives `Meets G`, and the composition is `False`. `Meets` is a
predicate of the graph. A free `Contains : Prop` would collapse the lemma to
`¬P ∧ P → False` and would not mention G.

`borodinKostochka_at_nine` is the live-regime slice: Δ = 9 implies
(max{8, ω})-colorable. Its type is not definitionally the general conjecture
`9 ≤ Δ → Colorable (max (Δ−1) ω)`. A kernel proof of the slice is a Δ=9
milestone; it must not settle the general campaign.

### Status / open gaps
- The closure lemma is formalized (logical composition). Instantiating `Meets`
  at a concrete 𝒞, and proving that 𝒞 is reducible and unavoidable, remains the
  discharging argument.
- `borodinKostochka_at_nine` is stated; the proof is `sorry`.
- Joint inhabitation of `KCritical G 9 ∧ G.cliqueNum < 9` is exactly a minimal
  BK counterexample at Δ=9 (unknown). SanityChecks witness the conjuncts
  *separately*: the empty graph is not 9-critical; K₉ is not K₉-free.

## Source
Konigsberg discharging closure (`BK.reducible_and_unavoidable_imp_no_counterexample`);
Borodin–Kostochka at the Δ=9 crux. See `docs/handoff/FULL_METHOD_DISCHARGING.md` Part C.

## Provenance
Agent-drafted stated target for the discharging engine; statement repaired so
`Meets` depends on G. Closure lemma proved as the propositional composition.

## Fidelity review
The empirical tool verifies a proposed (μ, rules, 𝒞) argument at D=9 and, on a
HIT, mints that 𝒞 is UNAVOIDABLE in 9-critical K₉-free graphs. This lemma is
the mathematical bridge from that HIT plus a reducible 𝒞 to “no such graph
exists,” hence BK at Δ=9. The empirical HIT stays tagged conditional on this
lemma: a Python unavoidability check is not a Lean `Meets` instance. The D=9
theorem is intentionally *not* `borodinKostochka` (Δ ≥ 9).

## Sanity checks
Empty-graph non-criticality, K₉ not K₉-free, the K₁₀ arithmetic probe for
`borodinKostochka_at_nine`, and the constant-false `Meets` probe live in
[`SanityChecks.lean`](SanityChecks.lean) (`example` only; independent of the
open Δ=9 sorry). See `docs/TRUST.md`.
