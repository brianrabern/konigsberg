# Reading queue for the K6 chain

One unit at a time, smallest first. Paths are in `bkdb` at commit `f6f21d4`
(`~/bk_run/bkdb`). Each unit says what a "yes" covers. Write the verdict in the
last column (`yes`, `no: <where it breaks>`, or `unclear: <what>`), with your
initials and the date, and commit; it comes back with the next `make bk-check`.

A "yes" from you moves a unit from *argued* to *read by one person*. It does not
make the chain proved: units 5 to 8 are long, and step 3 is a computation.

| # | Unit | Where | Length | A "yes" means | Verdict |
|---|---|---|---|---|---|
| 1 | Lemma 6(a): the Lean statement says what the paper's lemma says | `lean/BK/Lemma6a.lean`, theorem `lemma_6a`; prose in `research/swap/hist/K2X.md` §9(f) | 15 lines of statement | the hypotheses are the paper's (triangle is a whole component of a 3-part; at most two other neighbours of u in that part; G not 8-colourable) and nothing is assumed silently. The proof itself is machine-checked | |
| 2 | Virtual moves: the Lean statement says what the notes say | `formal/Konigsberg/Areas/Coloring/Mozhan/Exchange.lean` here: `Emb`, `Part`, `Part.In`, `Part.IsMin`, `virtual_move0`; prose in `K2X.md` §9(g), first paragraph | 40 lines of definitions and statement | `IsMin` by injections is the size-first minimum of the notes (for finite sets "A injects into B" is |A| ≤ |B|), `Part` is the partition of the notes, and the hypotheses of `virtual_move0` are what Lemma 4 gives. The proof is machine-checked; Lemma 4 is not | |
| 3 | The K2 case list is complete | `K2X.md` §1 | 25 lines | every way a K2 club can be entered three times falls under patterns I, II, III and the 189 listed cases | |
| 4 | Shared exit club, C in the 3-part e1 did not come from (cases I 8, II 13, II 62): steps (1) to (5) | `K2X.md` §9(j), paragraph "By hand, for C in the 3-part that e1 did not come from" | 12 dense lines | (1) fixes e1's nine neighbours; (2) {a, b, c1, c2, c3} is a K5; (3), (4) give a K6 with e1 when C is not active a third time; (5) when it is, the arrival x must be a mate of e1, impossible in I 8 and II 13. The sub-case x = g2 of II 62 is **not** covered: computation only | |
| 5 | Case II 17 by hand, steps (i) to (vi) | `K2X.md` §9(j), from "For C in e1's own part (II 17)" | 20 dense lines | each step follows from the ones before, Lemma 4, Lemma 5(a) in component form and Lemma 6(a); (vi) makes b adjacent to g2, which is not among b's nine neighbours | |
| 6 | The reduction to Lemma 9′ | `docs/K6_REDUCTION.md` §2 to §6 | 100 lines | Steps 1 to 3 give K6 from "no club is the first to be exhausted" | |
| 7 | Proposition L9 (3-part clubs) | `docs/LEMMA9_AUDIT.md` §3 to §5 | 70 lines | the fourth activation of a 3-part club is not the first bad event, for each kind of partner; the rules can be followed together | |
| 8 | Theorem T′ (path clubs) | `research/swap/hist/CANONICAL.md` §1 to §4, §8, §10 to §12, §14 | 300 lines | under canonical exit with rule C′ a path club is not the first to be exhausted | |
| 9 | K2 clubs by hand. First Lemma S (§1a, twelve lines), then the rest | `bkdb/docs/K2_HAND.md` §1, §1a; then §2 to §3c | 40 lines; then 270 | given the tools listed in its §1, Lemma S holds; then: every K6 claimed is a K6 (check the fifteen edges) and every case is there | |
| 10 | The three exhaustion lemmas in one shape; the profile calculus and Lemma H6 | `bkdb/docs/SENDER.md` §1 to §4, then §5 | 110 lines; then 60 | the table of §2 is a fair description of the three proofs; Lemmas V, W, H6 and Corollary U follow from the tools | |
| 11 | Lemma S in Lean says what the note's Lemma S says | `formal/Konigsberg/Areas/Coloring/Mozhan/Witness.lean`: `View`, `View.IsClub`, `View.IsEdgeComp`, `View.Deg0Le4`, `IsK6`, then the statement of `lemma_S` (about line 440); prose in `bkdb/docs/K2_HAND.md` §1a | 45 lines of definitions and statement | the four views (g at m2; v between; v and e after the entry) and the eleven static adjacencies are exactly what the note's proof uses, and each is something the history gives (K4-mates, the entry, Pairing's profile (3,4,2), a K3 whole component, at most four neighbours in a 3-part). The proof is machine-checked; that the views exist is not | |

Unit 9 is new (20 December) and is the best first read: it is short, it is ordinary graph
theory, and each case ends in six named vertices.

Units 1 to 5 are an afternoon. Units 6 to 8 are working notes, not a paper: if
they read badly, say so and a paper-style version will replace them here.

What reading cannot settle: the 189-case computation (unit 3 only covers the
list). A second implementation now exists and agrees (an agent's; unread), and unit 9
argues every case by hand, so that if unit 9 is right the computation is only a check.
