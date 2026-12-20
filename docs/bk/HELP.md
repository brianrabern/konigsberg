# Helping with K6 at Δ = 9

The plan is in [`PLAN.md`](PLAN.md). This file is the working arrangement between Brian (this checkout, a real Lean
and mathlib, more cores, a GitHub login, and the only pair of human eyes) and a
remote collaborator (a Claude session with none of those). The mathematics
lives in the `bkdb` repository; this file says what to run here and why.

## Where the proof stands (19 December 2026)

Target: G 9-critical, Δ = 9, ω ≤ 5 gives a contradiction. In Lean:
`Literature/Coloring/BK_K6AtNine` (stated, `sorry`). **Nothing below is proved.**
"Argued" = written out, read by no person. "Computed" = one implementation.

| Step | Statement | Status | Where (bkdb) |
|---|---|---|---|
| 0 | Colouring lemmas that need no minimality: Cranston–Rabern Lemma 6(a), component form of 5(a), degree bounds of the uncoloured vertex | **Lean-checked** with the pinned toolchain (Lean 4.31.0, CI run on commit `b80874e`, 20 Dec 2026; live axiom gate: propext, Classical.choice, Quot.sound) | here: `Literature/Coloring/CranstonRabern_PartitionColoringLemmas` |
| 0b | First statements that use minimality: an exchange keeps a size-first minimum (so does the virtual move); no exchange lowers σ; degree bounds next to the uncoloured vertex; every vertex of a 3-part has two neighbours in the bipartite part | **Lean-checked** with the pinned toolchain (CI on commit `ea47e04`, 20 Dec 2026). Minimality is stated by injections; Lemma 4 is an input | here: `Areas/Coloring/Mozhan`; `bkdb/lean/BK/Exchange.lean` |
| 1 | K6 follows if no club is the first to be exhausted in a rule-following move sequence (Lemma 9′) | argued | `docs/K6_REDUCTION.md` |
| 2 | 3-part clubs are not the first (Proposition L9) | argued; read by one referee agent | `docs/LEMMA9_AUDIT.md` |
| 3 | K2 clubs are not the first: 189 club-local cases | case list argued; 189 of 189 refuted by computation after four clause errors were found and fixed; a second implementation (an agent's) agrees; 149 of the cases also done by hand around one lemma (Lemma S), each ending in a named K6 or a count contradiction (argued, unread); 40 cases of one family rest on the computation only | `research/swap/hist/K2X.md`, `docs/K2_HAND.md` |
| 4 | Path clubs are not the first (Theorem T′) | argued; read by two referee agents | `research/swap/hist/CANONICAL.md` |

Taken as given: Rabern's catalogue of reducible configurations. Not done: any
step in Lean beyond 0 and 0b (Lemma 4 needs Brooks' theorem for Δ ≤ 3, which
mathlib does not have; nothing about move sequences is formalised); a second implementation of step 3; a person's reading.

## Each round

The collaborator leaves a bundle at `~/bk_run/inbox/konigsberg_k6.bundle`
(same name, same branch, every round). Two ways to build it.

**Through CI (nothing to install, working tree untouched).**

    cd ~/Code/konigsberg && git fetch ~/bk_run/inbox/konigsberg_k6.bundle bk-k6-at-nine:bk-k6-at-nine && git push origin bk-k6-at-nine

GitHub then builds the library against mathlib, runs the gates, and compiles
each file in `bk/scratch/` by itself (one `SCRATCH <file>: <verdict>` line; a
failing scratch file does not fail the job). The repository is public, so the
collaborator reads the run's log directly. About four minutes a round. You do
not need to paste anything; say "shipped" in the chat.

The fetch only fast-forwards the branch and never touches the files you have
open, so it is safe with work in progress on `main`. Once this branch is merged
into `main`, `make bk-ship` does the same, prints the incoming commits first,
and files the bundle away.

**Here (optional; for many rounds in a row, or offline).** Keep your main
checkout as it is and build in a second worktree:

    git worktree add ../konigsberg-bk bk-k6-at-nine && cd ../konigsberg-bk
    make bk-doctor          # what is missing, with the command for each
    make setup              # once: python, nauty, mathlib cache (about 5 GB), lake build
    make bk                 # pull, build here, write ~/bk_run/outbox/latest.md

`make setup` needs elan first; the doctor prints the install command.
`make bk-check ARGS=--fast` skips ruff and pytest. `make bk-status` shows both folders.

## The four things only you can do, most valuable first

1. **Compile.** The one-line fetch-and-push above, whenever a bundle arrives. This is what turns
   "written without a compiler" into "checked by Lean 4.31 + mathlib", and it is
   the only way the formalisation of the minimality lemmas can proceed.
2. **Read.** `docs/bk/READING.md` is a queue of short units, smallest first.
   Under the rules of evidence nothing becomes "proved" until a person has read
   it. One unit read and marked is worth more than another computation.
3. **Compute.** `make bk-job` lists the long runs; `make bk-job JOB=k2-rerun-A`
   runs one. A re-run on a second machine is a reproduction, not a second
   implementation, and the report should say so.
4. **Publish.** Merge the branch into `main` when a round is worth keeping.
   Sending the chain to Dan Cranston is yours to decide.

## What the relay will not do

It has no watch mode. Every pull, push and build of delivered code starts with
a command you typed, with the incoming commits and files printed; branches
only fast-forward, `main` is never shipped, and a checkout is refused while the
tree has uncommitted changes. Keep it that way: a loop that built or pushed
whatever arrived would give the sender unreviewed code execution on this
machine and write access to the repository.

## Computations on GitHub runners

`.github/workflows/bk-compute.yml` runs what `bk/compute/request.toml` names, against the
bkdb commit named there, whenever a push changes that file (or from the Actions page). The
first request is the whole K2 club computation, two streams side by side, verdicts compared
line by line with the logs committed in bkdb. A match is a reproduction on another machine,
not a second implementation.

## Layout

    docs/bk/PLAN.md                              the plan, with pass conditions
    docs/bk/BOOK.md                              the insights and the outline of a short proof
    formal/Konigsberg/Areas/Coloring/Mozhan/     the Lean development (axiom-gated by status.toml)
    bk/scratch/*.lean     Lean written without a compiler; compiled one by one, outside the library
    bk/compute/           what the bk-compute workflow runs
    bk/jobs.toml          named computations for a local machine (`make bk-job`)
    scripts/bk_relay.py, scripts/bk_compute.py   the relay and the CI driver; tests/test_bk_relay.py
    docs/bk/READING.md    the reading queue and its verdicts

A scratch file moves into the library once it compiles without `sorry`. Library files in
`Areas/Coloring/Mozhan` are machine-written and say so at the top; their statements are
unread until a unit of `READING.md` says otherwise.
