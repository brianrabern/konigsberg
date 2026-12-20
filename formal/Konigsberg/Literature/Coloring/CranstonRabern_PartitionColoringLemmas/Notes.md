# CranstonRabern_PartitionColoringLemmas

## Informal statement

Let G − u be partitioned into vertex sets with proper colourings, and let G have
no proper colouring with all those colours together.

* **Lemma 6(a).** If {x1, x2, x3} is a triangle that is a whole component of a
  part P0, and u has at most two neighbours in P0 outside it, then u is adjacent
  to x3. (In the paper: an uncoloured vertex adjacent to all but one vertex of a
  clique component of the right size is adjacent to all of it.)
* **Lemma 5(a), component form.** If a part splits into two blocks with no edge
  between them and u has at most two neighbours in each, u can be added to the
  part (three colours). So an uncoloured vertex with at most four neighbours in a
  3-colourable part has three of them in one component.
* **Degree bounds.** A vertex with at most 2 (at most 1) neighbours in a part can
  be added to it with 3 (2) colours.

## Source

D. W. Cranston, L. Rabern, Graphs with χ = Δ have big cliques, SIAM J. Discrete
Math. 29 (2015) 1792–1814; arXiv:1305.3526, section 2 (Lemmas 5 and 6). The
proofs here are direct recolouring arguments, not transcriptions of the paper's.

## Provenance

Written 2026-12-19 for the bkdb K6 programme (`bkdb/lean/BK/Lemma6a.lean`,
`bkdb/lean/BK/Static.lean`), where the same text compiles standalone with core
Lean 4. Lemma 6(a) is the fact that decides the last cases of bkdb's K2-club
computation (`bkdb/research/swap/hist/K2X.md`, section 9).

## Fidelity review

The lemmas are stated for a relation `adj : V → V → Prop` with symmetry and
irreflexivity as hypotheses, not for `SimpleGraph`, and for arbitrary colour
types, not `Fin k`; "3-colourable" is the instance `C = Fin 3`. "Whole component"
is the hypothesis `hcomp` (no edge from the triangle to the rest of the part).
"At most two neighbours outside" is `hout`, with the two candidates named. The
bridge to `SimpleGraph.Colorable` is not formalized. Probes are in
`SanityChecks.lean`.
