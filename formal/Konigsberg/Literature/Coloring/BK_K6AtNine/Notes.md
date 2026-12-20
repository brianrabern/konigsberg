# BK_K6AtNine

## Informal statement

Every graph with maximum degree 9 and chromatic number at least 9 contains a
clique on 6 vertices. This is milestone M2 of the Borodin–Kostochka programme at
Δ = 9. It is **open**: the entry is `stated`, proof `sorry`.

## Source

No published source. The best published clique bound for χ = Δ = 9 is 5.
Cranston–Rabern (arXiv:1305.3526) prove ω ≥ Δ − 3 for Δ ≥ 13 by Mozhan
partitions; the attempt recorded in the `bkdb` repository adapts that method to a
(3,3,2) partition at Δ = 9.

## Provenance

Statement written 2026-12-19 for the bkdb K6 programme (`bkdb/docs/STATUS.md`,
`bkdb/docs/K6_REDUCTION.md`). In bkdb the chain to this statement is "argued and
computed", read by referee agents only and by no person; nothing of it is
formalized here except the colouring lemmas of
`CranstonRabern_PartitionColoringLemmas`.

## Fidelity review

`χ ≥ 9` is spelled `¬ G.Colorable 8` and `ω ≥ 6` as `6 ≤ G.cliqueNum`, the same
spellings as `CranstonRabern_ChiEqDeltaBigCliques`. With `hΔ : G.maxDegree = 9`
the statement is about χ ≥ Δ = 9 exactly; for Δ ≤ 8 the analogous statement is
Brooks' theorem and is not claimed here. Probes are in `SanityChecks.lean`.
