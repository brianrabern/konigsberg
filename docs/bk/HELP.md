# Helping with K6 at Δ = 9

What this is: the working arrangement between Brian (this checkout, a real Lean
and mathlib, more cores, a GitHub login, and the only pair of human eyes) and a
remote collaborator (a Claude session with none of those). The mathematics
lives in the `bkdb` repository; this file says what to run here and why.

## Where the proof stands (19 December 2026)

Target: G 9-critical, Δ = 9, ω ≤ 5 gives a contradiction. In Lean:
`Literature/Coloring/BK_K6AtNine` (stated, `sorry`). **Nothing below is proved.**
"Argued" = written out, read by no person. "Computed" = one implementation.

| Step | Statement | Status | Where (bkdb) |
|---|---|---|---|
| 0 | Colouring lemmas that need no minimality: Cranston–Rabern Lemma 6(a), component form of 5(a), degree bounds of the uncoloured vertex | Lean-checked with a core Lean built from source; not yet with the pinned toolchain | here: `Literature/Coloring/CranstonRabern_PartitionColoringLemmas` |
| 1 | K6 follows if no club is the first to be exhausted in a rule-following move sequence (Lemma 9′) | argued | `docs/K6_REDUCTION.md` |
| 2 | 3-part clubs are not the first (Proposition L9) | argued; read by one referee agent | `docs/LEMMA9_AUDIT.md` |
| 3 | K2 clubs are not the first: 189 club-local cases | case list argued; 189 of 189 refuted by computation after four clause errors were found and fixed; five cases also need hand lemmas (virtual moves, the shared exit club), argued | `research/swap/hist/K2X.md` |
| 4 | Path clubs are not the first (Theorem T′) | argued; read by two referee agents | `research/swap/hist/CANONICAL.md` |

Taken as given: Rabern's catalogue of reducible configurations. Not done: any
step in Lean beyond step 0; a second implementation of step 3; a person's reading.

## One-time setup

The relay ships in the first bundle, so the first fetch is by hand:

    cd ~/Code/konigsberg
    git fetch ~/bk_run/inbox/konigsberg_k6.bundle bk-k6-at-nine:bk-k6-at-nine
    git checkout bk-k6-at-nine
    make bk-doctor          # lists what is missing, with the command for each
    make setup              # uv, nauty, elan toolchain, mathlib cache (about 5 GB), lake build

## Each round

    make bk                 # pull newest bundle from ~/bk_run/inbox, build, report

It prints the incoming commits and files before it checks them out, builds the
library, compiles each file in `bk/scratch/` separately, runs the gates, and
writes `~/bk_run/outbox/latest.md`. The collaborator reads that file. You do not
need to paste anything; say "ran it" in the chat.

`make bk-check ARGS=--fast` skips ruff and pytest. `make bk-status` shows both folders.

## The four things only you can do, most valuable first

1. **Compile.** `make bk`, whenever a bundle arrives. This is what turns
   "written without a compiler" into "checked by Lean 4.31 + mathlib", and it is
   the only way the formalisation of the minimality lemmas can proceed.
2. **Read.** `docs/bk/READING.md` is a queue of short units, smallest first.
   Under the rules of evidence nothing becomes "proved" until a person has read
   it. One unit read and marked is worth more than another computation.
3. **Compute.** `make bk-job` lists the long runs; `make bk-job JOB=k2-rerun-A`
   runs one. A re-run on a second machine is a reproduction, not a second
   implementation, and the report should say so.
4. **Publish.** `make bk-push` pushes the current branch (CI then builds it on
   a clean machine). Sending the chain to Dan Cranston is yours to decide.

## What the relay will not do

It has no watch mode and never pushes. Every build of delivered code starts
with a command you typed, after the incoming commits were shown to you. Keep it
that way: a loop that built whatever arrived would give the sender unreviewed
code execution on this machine.

## Layout

    bk/scratch/*.lean     work in progress, compiled one by one, outside the library and its gates
    bk/jobs.toml          the named computations
    scripts/bk_relay.py   the relay (standard library only); tests/test_bk_relay.py
    docs/bk/READING.md    the reading queue and its verdicts

A scratch file moves into `formal/Konigsberg/` (as a Literature entry or an
Areas module) once it compiles without `sorry` and its statement has been read.
