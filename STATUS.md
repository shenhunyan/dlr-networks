# Status

| Layer | What it is | Verified? |
|---|---|---|
| `paper/` (`main.tex`, `main.pdf`, `DLR.md`) | full statements and proofs | human proof; not machine-checked |
| `check/` | executable reference implementation + driver | yes — `python check/check.py all 6`: 42 checks pass, 0 counterexamples; `python check/closed_form.py 220`: 220 embeddable networks; `python check/linear_time.py`: 13,434 comparisons, 0 mismatches; `python check/test_iso.py 1500`: 1,500 isomorphic pairs + 1,500 perturbations, 0 mismatches |
| `lean/` | Lean 4 formalization (Lean 4.37.0, Mathlib v4.37.0) | yes — full build; zero `sorry` outside the trusted statement file `Challenge.lean`; `lake comparator` prints `Your solution is okay!`; all headline theorems depend only on `[propext, Classical.choice, Quot.sound]` |

## What "verified" means in `check/`

The driver enumerates every network reachable within the stated bounds (10,434 isomorphism
classes) and tests each theorem on them, plus randomised structures satisfying the hypotheses of
R1. `closed_form.py` compares the general closed form with the length of the shortest derivation
found by exhaustive search, over embeddable networks including non-constructible ones.
`linear_time.py` cross-checks the linear-time topological-sort implementation of A1 against the
older per-term reachability scan on all 10,434 reachable states and 3,000 random networks.
These are bounded tests; they search for counterexamples and do not replace the proofs in `paper/`.

## Lean layer

`lean/` is the machine-checked proof of the paper's results. It follows the trust-boundary
layout of `anthropics/formal-math` and `openai/math`:

* `Spec.lean` — definitions only, imports Mathlib alone (no proof, no `sorry`);
* `Challenge.lean` — the 28 claimed theorems, each stated with `sorry` in place of its proof;
* `DLR.lean` + `DLR/` — the proof library (no `sorry`);
* `Solution.lean` — proves every statement of `Challenge.lean` through the library;
* `scripts/PrintAxioms.lean` — `#print axioms` audit;
* `comparator.json` — `lake comparator` configuration (statement match, permitted axioms,
  kernel replay).

See [`docs/AUDIT.md`](docs/AUDIT.md) for the recorded commands and outputs, and
[`docs/STATEMENTS.md`](docs/STATEMENTS.md) for the paper-to-Lean statement map and fidelity notes.

## Known gaps

1. The Lean layer covers the paper's R1–R4, non-extensionality, Appendix A.9 propositions
   7(i)(ii) and 8(i)(ii), and Appendix B's number-system results (order types, integer and
   rational constructions, `√2`, Dedekind cuts, non-orderability of `ℂ`). It does not cover
   A.9 7(iii)(iv), propositions 9–10 (dimensions/Buckingham π), Appendix B.6 (step-count
   table), or the book's chapter-4 categories beyond the `Nat`-models of Table 4-1.
2. R3 is a construction, not a trimming argument; the trimming variant is still checked
   (23,155 instances) but the proof does not use it.
3. The two counting conventions do not have a general computability theorem in v0.5.0: for the
   successor chain the minimum charge is 3, and under the logarithmic surcharge only the upper
   bound `3 + ceil(log2(n-1))` is claimed.
