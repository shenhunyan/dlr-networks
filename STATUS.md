# Status

| Layer | What it is | Verified? |
|---|---|---|
| `paper/` (`main.tex`, `main.pdf`, `DLR.md`) | full statements and proofs | human proof; not machine-checked |
| `check/` | executable reference implementation + driver | yes — `python check/check.py all 6`: 42 checks pass, 0 counterexamples; `python check/closed_form.py 220`: 220 embeddable networks; `python check/linear_time.py`: 13,434 comparisons, 0 mismatches; `python check/test_iso.py 1500`: 1,500 isomorphic pairs + 1,500 perturbations, 0 mismatches |
| Lean 形式化 | 尚未公开 | 骨架（定义与陈述）仅在工作区外本地维护，5 个定理证明仍是 `sorry`；**不进仓库、不可引用**，待全部证明完成后再公开。 |

## What "verified" means in `check/`

The driver enumerates every network reachable within the stated bounds (10,434 isomorphism
classes) and tests each theorem on them, plus randomised structures satisfying the hypotheses of
R1. `closed_form.py` compares the general closed form with the length of the shortest derivation
found by exhaustive search, over embeddable networks including non-constructible ones.
`linear_time.py` cross-checks the linear-time topological-sort implementation of A1 against the
older per-term reachability scan on all 10,434 reachable states and 3,000 random networks.
These are bounded tests; they search for counterexamples and do not replace the proofs in `paper/`.

## Lean layer

No Lean code is published in this repository. A definitions/statements skeleton exists locally;
its proofs are not complete. It will be added only when every theorem is proved without `sorry`.

## Known gaps

1. Lean formalization has not started in the repository; proofs are pending.
2. R3 is a construction, not a trimming argument; the trimming variant is still checked
   (23,155 instances) but the proof does not use it.
3. The two counting conventions do not have a general computability theorem in v0.5.0: for the
   successor chain the minimum charge is 3, and under the logarithmic surcharge only the upper
   bound `3 + ceil(log2(n-1))` is claimed.
