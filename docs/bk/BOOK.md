# Toward the Book proof of K6 at Δ = 9

Written 19 December 2026 (evening, Pacific). This is an outline and a reading of what the
current proof has taught us. **It is not a proof, and the middle lemma below has no short
proof yet.** Status words as in `PLAN.md`.

## 1. What the theorem is

Mozhan's bound ω ≥ ⌊(2Δ+1)/3⌋ for χ = Δ is proved for Δ ≥ 10. At Δ = 9 it reads ω ≥ 6.
The partition method splits Δ − 1 colours into blocks of at least 3; at Δ = 10 that is
(3,3,3) and every obstruction is a K4. At Δ = 9 it is (3,3,2): one block is bipartite, and
its obstructions are odd cycles, which are not cliques. **K6 at Δ = 9 is the statement that
Mozhan's argument survives one bipartite part.** Everything hard in our proof is about that
one part.

## 2. The insights, in order of weight

1. **No slack.** A vertex that enters the bipartite part from a K4 has 3 neighbours in its
   own part, 4 in the other 3-part and 2 in the bipartite part: 3 + 4 + 2 = 9. All nine
   neighbours are named. This is the only place Δ = 9 is used, and it is used everywhere.
2. **Adjacency is memory.** A vertex moves once and stays. A later mover adjacent to it must
   land in its component. So two vertices of one K4 that go to the same part land in the
   same club ("mates land together").
3. **A club dies only when a mate returns** (Parity Lemma). An exhausted club of the
   bipartite part is an odd cycle of entrants. Consecutive entrants are K4-mates or come
   from different 3-parts; an odd cycle cannot alternate. Seven lines, no computation.
4. **The mate is bound elsewhere.** At the first entry, the mate's two neighbours in the
   bipartite part are the ends of one path. To return it must lose both, and the first
   entrant must gain a neighbour in its old part (the two-for-two swap, Lemma G). That is a
   conservation law, and it is what size-first minimality buys.
5. **Ties are information.** An exchange that keeps the potential gives another minimum
   partition, in which Lemma 4 fires again and names a new triangle joined to the hole.
   Every K5 in the proof comes from a tie.
6. **Three kinds of ending.** Every contradiction is an 8-colouring, a drop in the
   potential, or a vertex that would have to move twice.

## 3. The Book outline

Let G be 9-critical with Δ = 9 and ω ≤ 5. Take a (3,3,2) partition of G minus one vertex
(the hole) with the bipartite part maximum, then the fewest edges inside parts.

| Step | Statement | State of its proof |
|---|---|---|
| 1 | **Rigidity.** If the hole has exactly 3 (resp. 2) neighbours in a part, they form with it a K4 (resp. an odd cycle) that is a whole component; any vertex of it can be made the hole | published (Mozhan, Cranston–Rabern); the exchange half is Lean-checked here |
| 2 | **Terminal.** If the hole's component has a vertex that has not moved, it can move, or G has a K6 or a reducible K3 ∨ P4 | short table; argued |
| 3 | **Parity.** A component in which every vertex has moved contains two K4-mates, adjacent | Book quality already |
| 4 | **Returning mate.** If e and n are K4-mates and e has entered the bipartite part, n never enters e's component | **not Book quality**: four propositions for paths on ≥ 4 vertices, 189 computed cases for K2 |
| 5 | Steps 2–4: the hole moves for ever, but each vertex moves once | immediate |

A Book proof is steps 1, 2, 3, 5 as they are, plus a one-page proof of step 4.

## 4. Where a short proof of step 4 should come from

Three leads, none carried out.

* **One statement for all lengths.** A K2 club is a path club with L = 2. The hand proof
  for L ≥ 4 uses inner vertices of the path, which a K2 does not have; that is the only
  reason the K2 case fell to a computer. A proof of step 4 that never mentions inner
  vertices would cover both and delete the computation.
* **The twin swap.** At the moment n returns, e and n are twins over the two ends of the
  leftover. With n as the hole, put n into the bipartite part and e back into its old part:
  n then has one neighbour in the bipartite part, so G is 8-colourable unless e has three
  neighbours in one component of its old part that cannot be 3-coloured around it. In every
  case of the hand proof that component is **a triangle joined to e and not containing n**,
  and it is where the case ends (a K5 with e, then a second tie). A Book proof would get a
  contradiction or a K6 from that triangle directly. (This paragraph is a three-line
  observation made while writing this note; it is not checked elsewhere.)
* **Rabern's potential.** In his partition theorem (arXiv 1202.5855) the parts cover all
  of V and need no colourability, so every exchange is a competitor; a pure twin out of a
  K4 is then a tie (cost +1 +1 −2). Our proof breaks that tie with insight 1, not with a
  second potential. His framework with the no-slack count added is the most likely home
  of a short proof.

## 5. How Landon Rabern would see it, and what is new to him

He would recognise it as the Δ = 9 endpoint of his own Theorem 2.1: by our reading
(argued, `bkdb/docs/K6_REDUCTION.md` §3) outcome (1) of that theorem already gives K6, and
the move sequence is his vertex shuffle run on outcome (2).
His instinct would be to look for a d1-choosable configuration and end the argument
locally; the ones we tried do not work (K2 ∨ 2K2 is not d1-choosable, by hand; the
K5–K4–K5 chain is not d1-AT, computed), which is itself information.

What the work adds to his picture:

* the bipartite part taken **maximum first**, which gives "every outside vertex closes an
  odd cycle" for free; his potential charges one edge per vertex of that part, so it does
  not make the part maximum;
* the Parity Lemma and the reduction of all club bookkeeping to mates;
* that the tie he would meet is broken by naming neighbours, not by another potential;
* a three-line proof of Lemma 6(a) for arbitrary colour sets, kernel-checked;
* the canonical exit: on a long cycle the vertex next to the entrant leaves, so the hole's
  path through the bipartite part is forced and a path club is consumed in order.

## 6. Tests that would find the short proof or kill the idea

1. State step 4 for L = 2 and try the hand proof of Propositions D, E, F with "inner
   vertex" replaced by the twin swap. If it goes through, the 189 cases are redundant.
2. Run the engine on step 4 as one scenario family (mate returns, any L), not as club
   exhaustion. If it is refuted at round 0 by the facts alone, the facts used are the proof.
3. Redo insight 4 in Rabern's potential and see whether the tie closes with insight 1.
