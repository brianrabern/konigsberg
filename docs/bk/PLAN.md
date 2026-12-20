# Plan toward Borodin–Kostochka

Written 19 December 2026 (evening, Pacific), after the first full pass of the K6 chain.
Status words as in bkdb: *proved* = a complete Lean proof (no `sorry`, the three standard
axioms, the statement as given, hypotheses included); a human reading is not required
(owner's rule, 20 December 2026; the table below was written under the older rule, where
*proved* meant read by a second reader); *argued* = written, no Lean proof; *computed* = machine result, number of implementations
stated; *Lean-checked* = kernel-checked by the pinned toolchain in this repository's CI.

## 1. Stock

**The conjecture at Δ = 9** is four rungs (bkdb milestone ladder). None is proved.

| Rung | Statement | State |
|---|---|---|
| M2 | χ = Δ = 9 ⇒ ω ≥ 6 (`Literature/Coloring/BK_K6AtNine`) | every link written; nothing read by a person |
| M3 | no 9-mule has ω = 8 | partial: α ≤ 7 argued (Theorem H) |
| M4 | no 9-mule has ω = 7 | open, no method |
| M5 | no 9-mule has ω = 6 | open, no method |

**The partition method ends at K6.** The clique it yields is 9 − max rᵢ; K7 would need parts
(2,2,2,2), and the club lemma already fails in the Δ = 7 analogue (M₇,₂ with parts (2,2,2)). So K6 is a theorem worth banking (the bound at Δ = 9 has
been K5 since 1977), and it is not a step that repeats. BK itself needs new mathematics for
ω ∈ {6, 7, 8}; nobody has a route.

**The K6 chain.**

| Link | State | Weakness |
|---|---|---|
| Colouring lemmas 5(a), 6(a), degree bounds | Lean-checked | none |
| Exchanges keep a size-first minimum; virtual move; no σ-lowering exchange; degree bound next to u | Lean-checked (`Areas/Coloring/Mozhan`) | minimality is stated by injections; the definition is unread |
| Tools (J), Pairing, 6-S(b) for one view; the K6 of Lemmas S, S′, K, X = X2 and D4 from static adjacencies plus views | Lean-checked (`Areas/Coloring/Mozhan/Witness.lean`, 20 December; hypotheses shown satisfiable in `WitnessSanity.lean`) | snapshot form: that the views exist is the unformalised part (move sequence, Lemma 4, the case analysis); statements unread |
| A move sequence as a Lean structure (`Hist`: parts and active component at each time, one vertex moves per step; Lemma 4, (V), (C), the profile (3,4,2) as fields). From it, with no view among the hypotheses: Lemma S, Lemma S for consecutive mates, Lemma S′, Lemma X = X2, Lemma K, Proposition III | Lean-checked (`Areas/Coloring/Mozhan/History.lean`, 20 December; a model in K9 in `HistorySanity.lean`) | the fields of `Hist` are assumptions: that a counterexample has such a sequence is not formalised; the rest of the K2 case analysis, L9 and T′ are not written in it; statements unread |
| (D) derived from the fields of `Hist` (arrival, persistence, every K4 is an arrival plus a club); **the witness case of the K2 lemma for every pattern, with the structure of the two K4s derived**; the sender is idle or active exactly once between its two sends (the cases X1 and X2 named) | Lean-checked (`Mozhan/Dynamics.lean`, `Mozhan/Sender.lean`, 20 December) | as the row above: the fields are assumptions; the extremal leaves are not done. Full list: `bkdb/lean/PROGRESS.md` |
| Lemma 4 (K4 or odd cycle) | published (Cranston–Rabern, Mozhan) | used under the size-first potential, which is argued to change nothing |
| K6 ⇐ no club is the first to be exhausted | argued, 8 November | untouched since; never refereed |
| 3-part clubs (Proposition L9) | argued; one referee agent | the referee corrected one bullet twice |
| K2 clubs: 189 club-local cases | computed, one implementation; case list argued | four unsound clause constructions were found on 19 December and fixed; soundness now rests on a differential test with one moment |
| Path clubs (Theorem T′) | argued; two referee agents | 300 lines of working notes; engine results quoted in them predate the clause fixes; the must-fail test has no power against it |
| The rules can be followed together | argued | never checked by machine |

**Judgement (the author's, not a result).** The chain has been repaired after every
independent look so far. The chance that it survives an expert reading with no further
repair is not better than even. The likeliest places for a real gap, in order: Theorem T′,
the completeness of the K2 case list, the joint consistency of the rules.

## 2. Strategy

Bank K6 by attacking it, cheapest test first. Do not polish before the tests that could
kill it have run. In parallel keep one bounded probe on the next rung.

### Track A: K6 to a standard an expert accepts

| # | Task | Deliverable and pass condition | Who |
|---|---|---|---|
| A1 | **Transfer audit** (replaces the "must-fail audit" of the first version of this plan, which was wrong: see the note below the table). For each of L9, the K2 lemma, T′ and the reduction, name the first step that uses Δ = 9 and the first that uses two 3-parts, and check that the step fails for parts (2,2,2) at Δ = 7, where M₇,₂ shows the conclusion is false | A table: lemma, step, what it uses, why it fails at (2,2,2). Fails the chain if some lemma's proof never uses a 3-part or Δ = 9 | Claude; days |
| A2 | **Second implementation with certificates.** The 189 club-local cases re-encoded as plain CNF from the written specification (`K2X.md` §1, §2, the rule table), by a session that has not seen `hist.py`; solved with a proof-producing SAT solver; proofs checked by an independent checker; run by `bk-compute` | Both encodings refute the same 189 cases; every proof checks; every clause type in the new encoding cites the lemma it instantiates | independent agent + CI; 1–2 weeks |
| A3 | **A test graph for path clubs.** A non-8-colourable graph (or a partial structure) in which a size-first partition has a P3 path component on ≥ 4 vertices, so that T′ and the engine can be tested where they have power | One such instance in bkdb, or a written argument that none exists below a stated size | Claude |
| A4 | **The paper.** One self-contained manuscript: definitions, rules, the reduction, L9, T′, the K2 lemma with the computation as a certified appendix. Every lemma proved in the text or cited with the exact statement used | Sent to Dan Cranston only after A1 and A2 pass | Claude drafts; Brian reads and decides |
| A5 | **Lean, incrementally.** Next: Brooks' theorem for Δ ≤ 3 and the odd-cycle case (mathlib has neither), hence Lemma 4; existence of a size-first minimum; equivalence of the injection form with counting. Then the statement skeleton of the move sequence | Each piece lands in `Areas/Coloring/Mozhan` under the axiom gate. Not on the critical path of A4 | Claude via CI; hunts (`konig --until-proved`) for the named lemmas |

**Why A1 changed (20 December).** A must-fail instance for the whole chain would be a
9-chromatic vertex-critical graph with ω ≤ 5 in which the (3,3,2) process runs, and none is
known: C₅[K₃] with parts (3,2,2) is not one (the analogue of the conclusion there is ω ≥ 5,
which is true), and M₇,₂ with parts (2,2,2) only shows that the argument cannot work with
three bipartite parts. Test graphs with χ = 9 and ω ≤ 5 have Δ well above 9, so the degree
profiles the lemmas start from fail at once. The must-fail test therefore has little power
against this chain as a whole, not only against T′; what can be done is the transfer audit
above, and A3.

A full Lean proof of K6 (move sequences, L9, T′, the K2 lemma) is months of work and is not
planned before A1–A4. What Lean buys now is exact statements and a growing base that the
paper can cite as machine-checked.

### Track B: the next rung, bounded

| # | Task | Gate |
|---|---|---|
| B1 | Audit Theorem H (no K8 in a 9-mule with α ≤ 7) and the claims it rests on; state it in Lean | if the audit fails, M3 restarts from Rabern's Thm 7.2.23 |
| B2 | ω = 8 in general: the Hall-extension idea from bkdb's untried list (a K8 plus its outside neighbours plus Kempe swaps, as a finite search) | two weeks; stop and record if the search space does not close |
| B3 | Read Landon Rabern's unpublished notes (`monster.tex`, the survey draft) for statements usable at ω = 7, 8 | each usable statement into the ledger as "cited, unpublished" |

Track B gets at most a third of the effort until A1 and A2 have passed.

## 3. What this repository does for the plan

| Piece | Role |
|---|---|
| `formal/Konigsberg/Areas/Coloring/Mozhan/` | the Lean development of the partition method, under the same axiom gate as the Literature corpus |
| `Literature/Coloring/BK_K6AtNine`, `CranstonRabern_PartitionColoringLemmas` | the target statement; the published colouring lemmas |
| CI `lean` job | the compiler: a pushed branch is built against mathlib in about four minutes, and the log is public |
| CI `bk-compute` workflow | the computer: runs bkdb computations on GitHub runners and compares verdicts with the committed logs (`bk/compute/request.toml` says what) |
| `bk/scratch/` | Lean written without a compiler; one verdict per file; promoted to the library when green |
| `scripts/bk_relay.py`, `docs/bk/HELP.md` | the hand-run relay for bundles |
| `docs/bk/READING.md` | the reading queue |

Not used by this plan: the `--forever` discharging campaign. Its own notes say that
version 1 of the discharging engine cannot move the 9-regular residual, and the K6 work does
not go through it. The hunt mode is useful here in one way: `konig --until-proved`
against a named Lean lemma of A5.

## 4. What only Brian can do, most valuable first

1. ~~Give Claude push access~~ Done 19 December.
2. **Say yes or no to independent agents** for A2 (an implementer that sees only the
   specification) and for further referee rounds. Independence is the point; the author
   cannot supply it.
3. **Read** units 1–5 of `READING.md`. An afternoon; it is the only thing that moves a
   status from argued to read.
4. **Decide** when the paper goes to Dan Cranston (the plan says: after A1 and A2).

## 5. Next rounds

1. Done 20 December (UTC): the Mozhan library under the axiom gate; the K2 computation
   reproduced on GitHub runners (120 + 102 verdict lines identical to the committed logs);
   the branch merged into `main`; the session pushes to both repositories itself.
2. Done 20 December (UTC), in a weaker form than A2 asks: a second implementation of the K2
   computation by an agent that had the documents and not the code; all cases refuted in
   its model; case lists compared, none missing. No CNF, no checked proofs, not blind,
   unread (`bkdb/research/swap/agents/implementer/`).
3. Done 20 December (UTC): pattern I of the K2 lemma by hand, pattern III in part
   (`bkdb/docs/K2_HAND.md`). Later the same day: Lemma S, pattern III
   completely, pattern II in part; then every case (`BOOK.md` §8, §9). The K2 lemma now
   has a hand argument with no computation; it needs a reader, not certificates. The path
   proof and the K2 proof have the same shape (Parity, witness, extremal club).
4. A1, the transfer audit.
5. Brooks for Δ ≤ 3 stated in Lean; first hunt.
