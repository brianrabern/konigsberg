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
| 4a | **Witness.** If R sends a second member n into a component of the bipartite part that already holds its mate e, then n is the only vertex of that K4 that has never moved | one lemma for all lengths (§9): six lines and a K6 for K2 clubs (Lemma S), an exchange for paths (Proposition D) |
| 4b | **Extremal club.** So R is at its third activation and has made three sends, e, n and one more, before e or between e and n. Neither order is possible | **not Book quality**: Propositions E, F for paths; about three pages of ledger cases for K2 clubs (all argued by hand now, unread; the 189-case computation is a check) |
| 5 | Steps 2–4: the hole moves for ever, but each vertex moves once | immediate |

A Book proof is steps 1, 2, 3, 4a, 5 as they are, plus a one-page proof of step 4b.

## 4. Where a short proof of step 4 should come from

Three leads from the first pass. The first was tested and fails (§7.1); the fourth, found
while testing it, is the one that works so far (§7.3).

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

State on 20 December: test 1 done, negative (§7.1). Test 2 done in the form of an ablation
(§7.2). Test 3 not done. New tests in §7.5.

1. State step 4 for L = 2 and try the hand proof of Propositions D, E, F with "inner
   vertex" replaced by the twin swap. If it goes through, the 189 cases are redundant.
2. Run the engine on step 4 as one scenario family (mate returns, any L), not as club
   exhaustion. If it is refuted at round 0 by the facts alone, the facts used are the proof.
3. Redo insight 4 in Rabern's potential and see whether the tie closes with insight 1.

## 7. Second pass (19–20 December): the K2 case is a statement about joins

Sources: `bkdb/docs/K2_HAND.md` (the hand arguments), `bkdb/research/swap/hist/K2X.md` §12
(the computations), `bkdb/research/swap/agents/implementer/REPORT.md` (the second
implementation). Labels as everywhere: *argued* = by the author, unread; *computed* = one
run of one program unless said otherwise.

### 7.1 The path proof does not transfer (negative, argued)

On a cycle of length ≥ 5 the two-for-two swap of Lemma G (two mates into the bipartite
part, the two ends of the leftover out) lowers the number of edges inside parts by one.
On a triangle it changes nothing: it is a tie. The exchange of Proposition D loses three
edges instead of four. So for a K2 club the potential never decides; a tie only produces
another minimum partition. **Long cycles die by the potential; triangles only tie, and
die by K6.** That is why ω ≤ 5 is not used for path clubs and is used for K2 clubs.

### 7.2 What carries the computation (computed)

| | cases |
|---|---|
| all club-local cases | 189 |
| refuted by Lemma 4, Lemma 6(a) and the counts alone, no clique hypothesis in the solver | 151 |
| more with "no K6" only | 27 |
| more with the catalogue of reducible graphs | 4 |
| need an exchange or a virtual move | 7 |

A second implementation, written by an agent from the documents without the code, refutes
every case of its own list without the catalogue and without exchange search; its case
list, compared by program, has no case that the first list lacks. Neither model has been
read by a person.

### 7.3 The mechanism (argued)

Three tools do the work, all static and all already checked in Lean as statements about
colourings and exchanges:

* **Views.** Any vertex of the hole's K4 or triangle can be made the hole.
* **No slack.** A view in a triangle has 2 neighbours in the bipartite part and at most 4
  in each 3-part; with exactly 3 they form a K3 that is a whole component.
* **Joining** (Lemma 6(a)). A view with at most two neighbours in a 3-part outside a K3
  whole component is adjacent to all of that K3.

**Lemma K.** If two adjacent vertices e, e′ are in the triangle at two moments, and a
club {v, x, y} receives one arrival v′ in between (y leaves), and each of e, e′ is
adjacent to v and v′, then {e, e′} ∨ {v, x, y, v′} is a K6. Proof: Joining at the later
moment gives x, Joining at the earlier one gives y.

With these: **if the first two entrants of a K2 club are mates, G has a K6** (Proposition
I, four short cases by where a and b go; 36 of the 189 cases). **If the last two are mates
and their club was not active since the first triangle, {e1, b} ∨ (their K4) is a K6**
(Proposition III, six lines). Every K6 found is *a K2 component of the bipartite part
joined to a K4 of a 3-part*: the K4 that sends the next entrant, or the K4 that a or b
makes when it lands.

Not done by hand: mates first and third (pattern II, 73 cases, except the three where b
returns to the mates' club: the implementer agent's appendix A′), and one sub-family of
pattern III.

### 7.4 How Landon Rabern would see it now

It is his subject: joins. The proof of Cranston–Rabern's big-clique theorem builds the
clique by showing two clubs are joined; here the second club is a K2 in the bipartite
part and the clique is K2 ∨ K4. The contradiction for a K2 club is never a recolouring
and never a reducible configuration; it is the clique itself. Two of his static lemmas
sit next to it and are not needed so far: a K4 has at most three common neighbours
(his join lemma: K4 ∨ E4 is d1-choosable), and a triangle has at most five (computed
from the catalogue). What he would learn: with the bipartite part taken maximum first,
the no-slack count 3 + 4 + 2 does for a 2-part what r ≥ 3 did for him, case by case.
What he would ask: for one lemma that says "a K2 component is joined to the K4 that
feeds it" without cases. We do not have it.

### 7.5 Next tests

1. Pattern II by hand with the same three tools. The mates e1, e3 are not consecutive, so
   Lemma K needs a pair other than {e1, e2}; candidates are {e1, b} at T1, T2 and
   {e1, e2} at T2, T3 with the club of the stranger e2.
2. Pattern III, the open sub-family (the mates' club active once between the first
   triangle and its first send, b to the other part): a K5 {e1, b, e2, e3, c} is already
   there; find its sixth vertex or the count that fails.
3. Proposition I without the third entry: "two mates never enter a K2 club one after the
   other". The second implementation says this holds in the five cases it tried.
4. Then steps 1, 2, 3, 5 plus Propositions I, II, III would be a proof of K6 with no
   computation in the K2 case. Path clubs keep their four propositions.

## 8. The key insight (20 December, evening)

Source: `bkdb/docs/K2_HAND.md` §1a, §3a to §3c. Argued, unread; Lemma S was tested for
consistency against the second implementation and not refuted in any of 78 cases.

### 8.1 The insight

**Count the entrants, not the exits, and look at the club that sends two of them.**

Cranston–Rabern's Lemma 9 counts the sends of a club and needs three of them to find two
that go to the same place. A K2 club is exhausted after two sends: one short. That one
missing send is the whole difficulty of Δ = 9. But the same club has three *entrants*
from two 3-parts, so two of them are K4-mates, sent by one club R. The K2 lemma is a
statement about R: no club sends two of its members into the same K2 club.

**Lemma S (the witness).** When R sends the second mate n into the K2 component {e, v},
let g be any other member of that K4 that has never moved. Then {e, v} ∨ (that K4) is a K6.

Proof, complete: g is adjacent to e (they were in R together). g is unmoved in a K4 that
sends into the bipartite part, so its two neighbours there lie in one component; one is e,
so the other is v. Now v has two neighbours n, g in R's K3, at a moment between the two
sends when v is in the triangle, so v is adjacent to the third; and after n has entered,
v and e each have two neighbours in what is left of the K4, so each is adjacent to the
arrival. ∎

No exits, no coincidences, no patterns: the three things that made 189 cases.

### 8.2 What is left after it

If there is no witness, n is the only unmoved vertex of its K4: R is at its third
activation. That is the extremal case of Lemma 9, the same place where every path-club
survivor sat on 11 December. There R has made three sends, the two mates and one more
vertex x, before the first mate (X1) or between the two (X2).

| Mates enter | X1 | X2 |
|---|---|---|
| 1st and 2nd (pattern I) | by hand | by hand |
| 2nd and 3rd (pattern III) | by hand | by hand |
| 1st and 3rd (pattern II) | by hand | exits (0,1) and "a or b is the arrival in between" by hand; **the rest open: 40 of the 189 computed cases** |

The hand arguments in the extremal case use one more idea, **the ledger**: a vertex that
sits in three successive triangles has exactly 2 + 3 + 4 neighbours each time, so every
move of a neighbour must be paid for by another, and a side with exactly 3 is a club.
Two lemmas came out of it: Lemma X (the departed vertex x and the next arrival in one
club give a K6) and Lemma S′ (two witnesses at the first send give Z ∨ K4).

### 8.3 Lessons

1. **The case list was the wrong coordinate system.** 189 cases indexed by exits and
   coincidences hid a two-way split that needs neither: is R at its second activation or
   its third.
2. **The potential decides nothing on a triangle.** Every exchange we tried is a tie.
   The contradiction is the clique, and the clique comes from Lemma 6(a) twice.
3. **Pairing is the lemma that reaches across.** "An unmoved vertex of a K4 that must
   send into the bipartite part has both its neighbours there in one component" turns one
   known edge into two. Lemma S, Lemma S′ and binding are all this.
4. **What found it.** Not more search. An ablation (which facts carry the refutations),
   a second implementation that named the facts differently, and an oracle on it (which
   edges are forced when "no K6" is removed). The solver was used to ask questions, and
   the answers were then proved by hand.
5. **Vacuous cases cost a day's confidence.** One case of the first hand proof was empty;
   the second implementation's control runs exposed it.

### 8.4 What Landon Rabern would see

Lemma S is his kind of lemma: a local witness, a join, a clique, six lines. He would
say that the K2 club was never the object; the 3-part club R is, and R is one of his.
He would not be surprised that the remainder is the extremal club; that is where his own
Lemma 9 does its work. He would ask whether Lemma S has a version for path clubs (a
witness at the send of the returning mate), which would replace Propositions D, E, F.
We have not tried.

### 8.5 Next

1. Pattern II, X2, the three open exit pairs. For (0,0) the ledger already forces: b joins
   the club of a, one neighbour q of e1 moves into that same club, and g2 joins the club of
   the other two.
2. Lemma S for path clubs.
3. A person reads `K2_HAND.md` §1 and §1a (40 lines). That is now the shortest path to a
   checked piece of this proof.

## 9. The bottom (20 December, night)

Source: `bkdb/docs/K2_HAND.md` (all sections), `bkdb/research/swap/hist/CANONICAL.md` §10.
Everything argued, nothing read by a person.

### 9.1 The K2 lemma has a hand argument for every case

The last family (mates first and third, their club active in between) is done in
`K2_HAND.md` §3c. So "no K2 club is the first to be exhausted" is argued with no
computation: the reduction to two mates, Lemma S, and the extremal cases. The extremal
part is a nested case analysis written in one day; one empty case was already found in
it once. It is a detailed claim.

### 9.2 The path proof and the K2 proof are the same proof

Lemma S is Proposition D of the path-club proof at length 2. Both say: *the mate that
closes the component is the only unmoved vertex of its K4.* Both start the same way: a
second unmoved vertex has its two neighbours in the bipartite part in one component, one
of them is the first mate, so it is adjacent to the other end; then Lemma 6(a) joins the
ends to the K4. On a path the two ends are not adjacent and Proposition D needs an
exchange to finish. On a K2 they are adjacent and the six vertices are a K6. The
"transfer test" of §7.1 failed because it transferred the exchange, which is the part
that differs, instead of the first two steps, which are the part in common.

| | paths on ≥ 4 vertices | K2 clubs | 3-part clubs (Cranston–Rabern) |
|---|---|---|---|
| two mates sent by one club R | Parity; they are the first and the last entrant | three entrants, two parts | three sends, two parts |
| witness case: R at its second activation | Proposition D (exchange) | Lemma S (K6) | Claims 1 to 5 use a later activation instead |
| extremal: R at its third activation, third send before the first mate | Proposition E | X1: Propositions I, III, §3b | Lemma 9 itself is the bound |
| extremal: third send between the mates | Proposition F | X2: §2, §3, §3c | |

So the theorem "no club is the first to be exhausted" is one statement about the
*sender*, for every kind of club:

> **A 3-part club never sends two of its original members into the same club.**

Exhaustion of any club forces this (pigeonhole or parity), and Cranston–Rabern's Lemma
9, Theorem T′ and the K2 lemma are its three cases by the kind of receiver.

### 9.3 What is Book quality and what is not

* Book quality: the statement above; the reduction to it; the witness lemma (4a).
* Not: the extremal club (4b). There R has spent a send somewhere else, and the proofs
  follow that third vertex case by case. For K2 clubs every case ends in a join of one
  of three shapes: a K2 component with a K4, a triangle of the bipartite part with a K3
  club, or three vertices of R's K4 with a K3 club of the other 3-part that has traded
  two vertices with R (Lemmas X, X2).

**The remaining question, stated exactly.** Let R be at its third activation when it
sends the second mate n after e, with third send x. Prove in one argument, for K2 clubs
and paths together, that this is impossible. The cases suggest what the argument is
about: with no slack, R's three arrivals and x must be found among the four neighbours
of e in the other 3-part, and two of them land in one club there.

### 9.4 Lessons added

6. **The failed test was the right test done wrong.** "Does the path proof transfer?"
   was answered no after trying its last step. Its first step transferred verbatim and
   was the key.
7. **Extremal cases recur.** Path survivors on 11 December, the K2 remainder now,
   Lemma 9's bound: every hard case in this project is a club at its last activation.
   That is where a Book proof has to work.

### 9.5 Next

1. A person reads `K2_HAND.md` §1, §1a (40 lines), then the rest.
2. One proof of 4b for both kinds of club (§9.3).
3. Rewrite Theorem T′ in this shape (Parity → witness → extremal), which should shorten
   it and makes the K6 proof one argument with three receivers.

## 10. Items 2 and 3 of §9.5 (20 December, late night)

Source: `bkdb/docs/SENDER.md`. Argued, unread.

**Item 3, done: Theorem T′ in the shape P → B → W → X.** The path proof and the K2 proof
are written side by side in the same four steps. The Witness Lemma is stated once for
every length: its first two steps are common, then a K6 for a K2 and Proposition D's
exchange for a path. Nothing in T′'s proof was changed; it was restated, and its long
step (Proposition D, steps 3 to 8) is summarised and cited, not re-derived.

**Item 2, not done: there is still no single proof of the extremal step.** What was found
instead:

* A calculus on the sender's side that does not look at the receiver. Every vertex of an
  active K4 is **homed** (exactly three neighbours in the other 3-part: a club it could
  move to) or **paired** (two neighbours in the bipartite part, the ends of one component).
  A homed vertex can be moved virtually, which makes the vertices of its home into
  holes; a paired vertex adjacent to the first mate is adjacent to the other end.
* **Lemma H6.** In the extremal case the six vertices that are ever in R, three originals
  and three arrivals, form a K6 as soon as one arrival is homed at the right moment. This
  holds for every receiver.
* For K2 receivers this gives exit-free arguments of three or four lines for all of X2
  when the mates enter one after the other and for part of X1 (Corollary U).
* **Why it stops there.** The path endings use that the two ends of a path are not
  adjacent (Lemma H′, Proposition E steps 4 and 5, Proposition F). For a K2 club those
  statements are false, and the same branches are closed by K6s that involve where the
  receiver's two vertices went. So the two proofs agree up to the point where the
  receiver's own shape enters, and differ after it. Whether a statement exists that
  covers both endings is open; I do not have a candidate.

The Book outline of §3 stands: steps 1, 2, 3, 4a, 5 are short; 4b is three pages for K2
clubs and two propositions for paths, with a common opening.

## 11. Literature check (2026-12-20)

Source: `bkdb/docs/LITERATURE.md` (made from abstracts, search extracts and machine summaries
of the papers, not from a line-by-line reading).

* **The statement.** χ ≥ Δ = 9 ⇒ K6 was not found in the literature. It is the Δ = 9 case
  of Cranston–Rabern's Conjecture 1 (K_{Δ−3} whenever χ ≥ Δ; arXiv 1305.3526), which they say
  is open for Δ ∈ {6, 8, 9, 11, 12}. The known bound at Δ = 9 is K5.
* **Theirs.** Mozhan partitions with a designated vertex, moves, clubs, "joined", Lemmas
  4–9, the end of the proof, all for parts with r_i ≥ 3; Rabern's destroy-the-component
  swap; the classification of d1-choosable joins, which contains both static lemmas of
  §7 (so those are not new, and the published triangle statement is stronger than ours).
* **Not found elsewhere.** A part with r = 2; the size-first potential; Pairing; Parity
  and the canonical exit; the Witness Lemma; homed/paired and Lemma H6; the statement
  about the sender.
* **Checked against the sources.** Rabern's partition theorem (arXiv 1202.5855, Theorem
  2.1) outcome (1) gives a K6 as `K6_REDUCTION.md` §3 says; K3 ∨ P4 and K4 ∨ E4 are
  d1-choosable (recomputed by Alon–Tarsi), as used in the terminal analysis.

## 12. Correctness check (2026-12-20)

Source: `bkdb/docs/STATUS.md` (last entry), `bkdb/research/swap/agents/referee/REPORT8_K2HAND.md`.

* An agent that did not write the notes read the K2 hand argument (`K2_HAND.md` §1a–§3c)
  and the new parts of `SENDER.md` line by line: no mathematical error, no missing case;
  every claimed K6 has its 15 edges listed with reasons.
* The author re-read the same sections in a fresh context: no error; three one-line
  justifications that the text lacked were added.
* Repaired: four wording errors, three presentation gaps, and one over-statement. The
  statement of §9 about the sender must be read with the qualifier **"as the first bad
  event"**: for a K2 club whose first two entrants are mates, the argument uses the third
  entry, so a double send into a K2 club that is never entered again is not excluded.
* Not re-checked in this round: Lemma 4 under size-first, existence of a rule-following
  sequence, Proposition L9, Theorem T′ (earlier agent rounds only).
* Standing: argued; two model readings and two engines agree; read by no person.

## 13. Lean: the witness layer (2026-12-20)

`formal/Konigsberg/Areas/Coloring/Mozhan/Witness.lean` (core Lean; CI green on `e6922ee` with
the pinned toolchain, mathlib and the live axiom gate). **This is not a Lean proof of K6 at
Δ = 9, nor of the K2 lemma.**

* Checked: for one *view* (a vertex left uncoloured, the rest covered by three properly
  coloured sets) the tools (J), Pairing and 6-S(b); and from static adjacencies plus a few
  views, the K6 of Lemma S, Lemma S′, Lemma K, Lemma X = X2 and D4.
  `lemma_S_simpleGraph` (`Proofs.lean`): for a `SimpleGraph` that is not 8-colourable,
  the hypotheses of Lemma S give `¬ G.CliqueFree 6`.
* `WitnessSanity.lean`: the hypotheses of the five lemmas hold together in K9, and (J)
  fails without non-8-colourability. So the lemmas are not true for lack of models.
* Not checked: that the views exist at the moments the note names. That is the move
  sequence, Lemma 4 under size-first, and the case analysis of `K2_HAND.md` §2–§3c.
* The witness lemma compiled as the note states it: no hypothesis had to be added
  beyond what the hand proof uses (four views, eleven adjacencies).

## 14. Lean: the move sequence as a structure (2026-12-20, later)

`formal/Konigsberg/Areas/Coloring/Mozhan/History.lean`. **Still not a Lean proof of K6 at Δ = 9
or of the K2 lemma.** One more layer, and the first that speaks about time.

* `Hist adj`: a move sequence of length N. At each time every vertex has a part and there is
  an active component; at each step one vertex of the active component changes part and
  nothing else does. The inputs of the notes are fields: the active component is a whole
  component and a clique in a 3-part (Lemma 4); (V); (C) at most four neighbours in another
  3-part; the profile (3,4,2) when a K4 sends into the bipartite part.
* Proved from it, with no view among the hypotheses: departure (`club_after`: a K4 minus the
  vertex that moves is a K3 whole component at the next time), entry, **Lemma S**, Lemma S
  for consecutive mates (hypotheses: the two K4s, the two moves, g never moved, the K2
  component entered), Lemma S′, Lemma X = X2, Lemma K, Proposition III with its binding step.
* `HistorySanity.lean`: a three-move sequence in K9 satisfies every field and the hypotheses
  of Lemma S. So the structure is consistent.
* What this buys: the hand argument's language (times, parts, components, who has moved)
  now exists in Lean, and five of its K6s are derived in it. What it does not: the fields
  are assumed, and the ledger cases of `K2_HAND.md` §2–§3c, appendices A, A′, B,
  Proposition L9 and Theorem T′ are not written in it.

## 15. Lean: the witness case is complete in the move sequence (2026-12-20, later still)

`Mozhan/Dynamics.lean`, `Mozhan/Sender.lean`. `Hist` now also carries the start convention, "each
vertex moves at most once", "the active component of a 3-part is a K4" and the triangle fact.

* **(D) is derived, not assumed:** a vertex keeps its part while it does not move; a K3 whole
  component is never active; arrival; every K4 after time 0 is the last arrival plus a club;
  a club persists while none of its vertices moves.
* **`Hist.witness_K6'`:** a club sends e and later n into the bipartite part, n enters the K2
  component {e, v}, and the second K4 has a never-moved member besides n. Then the graph has
  a K6. Nothing is assumed about the two K4s; `Hist.witness_structure` derives them by
  following the club between the two sends (an arrival in between would make a K4 with no
  vertex allowed to move). This is Lemma S of the note for every pattern.
* **`Hist.sender_idle_or_once`:** with no witness hypothesis, the sender is idle between its
  sends (Lemma S or X1) or active exactly once (X2), with the K4s and clubs named. This is the
  frame on which the extremal leaves hang.
* Still not a proof of the K2 lemma: the extremal leaves (about 24), the pattern split and
  the appendices are not done. The list is `bkdb/lean/PROGRESS.md`.

## 16. Top down: the skeleton (2026-12-20; version 2 the same day)

The main line exists in Lean as one file, `bk/scratch/Skeleton.lean` (master copy: bkdb
`lean/BK/Skeleton.lean`; in words, with the rules and a comparison with Landon Rabern's own
proofs: bkdb `lean/PROOF.md`). `k6_at_nine` is proved from six lemmas that are still `sorry`.

    k6_at_nine
    ├── critical           a counterexample gives a critical one                 proved
    ├── walks              walks of every length                                 proved from:
    │   ├── partition      an optimal partition exists: a walk of length 0       sorry
    │   └── step           a walk can be made one move longer                    proved from:
    │       ├── structure_lemma   Lemma 4 for every partition of a walk          sorry
    │       ├── supply     the active component has a vertex that has not moved
    │       │   ├── no_exhaust_three   K4 of a 3-part                            sorry
    │       │   ├── no_exhaust_edge    triangle of the bipartite part            sorry (witness case proved)
    │       │   └── no_exhaust_path    longer odd cycle                          sorry
    │       └── shuffle    a vertex that has not moved can move; optimality kept sorry
    └── too_long           a walk is no longer than the number of vertices       proved

Version 2 fixes two weak spots of version 1. The rules are stated in full (S3F, the order of
targets in the bipartite part, canonical exit, rule C′). And Lemma 4 is a lemma of its own
(`structure_lemma`): a `Walk` is the bare sequence and carries no K4, cycle or degree fact,
so `partition` and `shuffle` do not have to produce them.

This proof does not end as Cranston and Rabern's does (a stuck vertex and joined clubs). A
vertex that has not moved can always move, so a walk never stops; the contradiction is with
"each vertex moves at most once".

## 17. The first lemma of the main line closed; where this generalises (2026-12-20, evening)

`partition` is proved in Lean (bkdb `lean/BK/Partition.lean`): a finite graph that has a (3,3,2)
partition has a size-first minimum one, and in a graph with maximum degree at most 9 and no
8-colouring the left-out vertex has at most three neighbours in one of the two 3-parts
(it has at least 3, 3, 2, and 4 + 4 + 2 > 9). `shuffle` is reduced to `move_exists` by a
bookkeeping lemma that is proved (`Walk.extend`). The rules are now a property of one step, and
canonical exit is conditional on a neighbour of the latest entrant not having moved. Five
lemmas are still `sorry`: `structure_lemma`, `move_exists`, `no_exhaust_three`,
`no_exhaust_edge`, `no_exhaust_path`.

Where this goes after K6 (bkdb `docs/GENERALISE.md`, a plan, nothing proved): the five open
cases of Cranston and Rabern's Conjecture 1 are exactly the degrees that need bipartite parts,
one for Δ = 6, 9, 12 and two for Δ = 8, 11. The short ending (a count) is special to three
parts. The method cannot give more than K7 at Δ = 9; Borodin–Kostochka itself needs a
further idea.

