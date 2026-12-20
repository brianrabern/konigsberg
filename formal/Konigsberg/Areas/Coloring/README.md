# Areas/Coloring

The exemplar vertical — built full-stack, end to end, as the template other
areas copy.

- `Basic.lean` — definitional layer (choosability, classical criticality).
  **Human-owned; reviewed before any dependent work.** Do not delegate.
- `Irreducible.lean` — f-irreducibility / G-numberings (Rabern PRIMARY notion);
  `basicIrreducible` seeds the edge lower bounds.
- `Lemmas.lean` — lemmas over those definitions.

Coloring-specific definitions live here, never in `Foundations/`.
- `Mozhan/` — the (3,3,2) partition method for K6 at Δ = 9 (docs/bk/PLAN.md).
  `Exchange.lean` is core Lean (minimality by injections); `Proofs.lean` is the
  mathlib side; `status.toml` puts the claims under the axiom gate.
  **Machine-written and kernel-checked; statements not yet read by a person.**
