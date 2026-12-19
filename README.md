# DLR networks — exact generation, minimum derivation length, and a machine-checked proof

**A decidable generation system for finite structured sets: distinction, linking, recursion (DLR) —
characterization, linear-time decision procedure, commutation, minimum derivation length, and a
complete Lean 4 formalization.**

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24964382.svg)](https://doi.org/10.5281/zenodo.24964382)

`dlr-networks` is the public repository for the **DLR generation system** (Distinction, Linking,
Recursion) on finite networks and for the paper *Constructibility and minimum derivation length in
DLR networks* (Chen, 2026, v0.5.0). It contains the full proofs, a dependency-free executable checker,
and a Lean 4 formalization with zero `sorry` outside the trusted statement file.

## What this repository is (and what to search for)

If you are looking for a **Lean 4 formalization of graph rewriting / structured sets / a decidable
constructibility theorem**, this is the right repository. It is **not** about deep learning or
actors (the other common meanings of "DLR"); the acronym here is **Distinction–Linking–Recursion**.

| Search terms | Where they apply |
|---|---|
| `DLR networks`, `Distinction Linking Recursion`, `structured sets`, `formal ontology` | the system itself |
| `constructibility`, `finite graph generation`, `graph rewriting` | R1 (exact generation) and the linear-time decision procedure |
| `hereditarily finite sets`, `well-founded sets`, `extensionality` | the non-extensionality result |
| `Lean 4 formalization`, `Mathlib`, `machine-checked proof` | the `lean/` layer |
| `minimum derivation length`, `rewriting cost`, `commutation`, `closure` | R2, R3, R4 |

Relationship to the book *Concept and Existence* (《概念与存在》), Appendix A: the paper gives the
mathematical core of the generation system in Appendix A; Appendix B (number systems) and A.9
(extension order) are formalized in `lean/` as well. The book itself is not in this repository.

## The system in one paragraph

A *network* is a finite structure `N = (V, E_D, E_L, end, ι)`: `V` terms; `E_D` difference edges
(each with two distinct endpoints); `E_L` link edges (endpoints may coincide, multiple edges
between the same pair allowed); `ι` assigns to each term a finite set of *subnetworks* (its
internals). Three operations generate networks from the empty one:

- **D** (differentiate, from *Distinction*): add two fresh terms with no internals, plus one difference edge between them;
- **L** (link): add one link edge between any two existing terms (possibly the same one);
- **R** (recurse, from *Recursion*): given a subnetwork `S` with at least one edge, either create a fresh term `t`
  with `ι(t) = {S}` (R⁺), or add `S` to `ι(t)` for an existing `t` with `ι(t) ≠ ∅`,
  provided `t ∉ cl(S)` (R⁰).

`cl(S)` is the transitive closure of "take a term of an internal subnetwork", computed in the
current network. The proviso `t ∉ cl(S)` is the well-foundedness condition: a recurse step may not
contain its own output.

## The four results

| # | Statement | Status |
|---|---|---|
| **R1** | A finite network is constructible **iff** (a) every term with empty `ι` is the endpoint of exactly one difference edge and every term with non-empty `ι` of none, (b) every internal subnetwork has at least one edge, (c) the relation `◁` is acyclic. A linear-time decision procedure is given in the paper and implemented, not machine-checked as a complexity bound. | proof + exhaustive check |
| **R2** | Two distinct applicable non-`D₁` operations commute up to isomorphism, except possibly two recursions: applying `(S,t)` blocks `(S′,t′)` iff `t ∈ cl(S′)` and `t′ ∈ cl(S)`, a symmetric condition, so either both orders work or neither does. Hence the endpoint of a derivation depends only on which operation instances were applied. | proof + exhaustive check |
| **R3** | Every embeddable `X` has a witness of exactly minimal length `len(π) = |X|₀ = ⌈k/2⌉ + |E_L| + Σ_x |ι_X(x)|` (with `k` the terms without internals). The witness is built, not obtained by deleting steps from an arbitrary derivation. | proof + exhaustive check |
| **R4** | Closed form for every embeddable `X`: `|X|₀ = ⌈k/2⌉ + |E_L| + Σ_x |ι(x)|`, where `k` counts the terms of `X` with empty `ι`. For constructible `X`, `k = 2|E_D|`, so `|X|₀ = |E_D| + |E_L| + Σ_x |ι(x)|`. For successor chains the paper gives an upper bound under the counting conventions, not a proof of optimality. | proof + exhaustive check |

Two structural remarks are proved along the way:

- **The class is not the class of hereditarily finite sets.** Extensionality already fails at the
  first distinction: `D₁` produces two terms with no members at all, and they are distinct. Two terms
  may also share their `◁`-members and differ in their internals (`{0,1}` recursed along a difference
  edge vs. along a link edge). So the characterization cannot be read off from Mostowski's collapsing
  lemma, which needs extensionality.
- **The system has no universal term.** Networks are finite and "gathering infinitely many terms
  into one" is not an operation, so there is no term standing for "all terms". This is the formal
  counterpart of the fact that the claim "every proposition can be located" cannot itself be
  located as a term.

## Lean 4 formalization

`lean/` is a self-contained Lake project: Lean `v4.37.0`, Mathlib `v4.37.0`
(pinned in `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`).
All proofs are complete: no `sorry` appears anywhere outside the trusted
statement file `lean/Challenge.lean` (where each theorem is stated with `sorry`
in place of its proof by design).

The layout follows the OpenAI / Anthropic `formal-math` model of a **trust
boundary**: what a reader must read is separated from what a machine checks.

```
lean/Spec.lean          definitions only, no proofs, imports Mathlib alone (the trusted meanings)
lean/Challenge.lean     statements of every claimed theorem, each with `sorry` (the trusted claims)
lean/DLR.lean           proof library entry point (imports Spec and DLR/)
lean/DLR/Steps.lean     operations, one-step relation, invariants, reachability necessity
lean/DLR/R1.lean        R1 necessity/sufficiency (constructible_iff) and helpers
lean/DLR/R3.lean        R3 host, R4 lower bound and closed form, R2 commutation,
                        isomorphism form `constructible_iso`, Appendix A.9 results,
                        concrete networks of Table 4-1
lean/Solution.lean      proves the statements of Challenge.lean via the library
lean/scripts/PrintAxioms.lean   `#print axioms` audit for every headline theorem
lean/comparator.json    lake-comparator configuration (statement match + axiom + kernel check)
```

To check (from `lean/`):

```bash
lake exe cache get                     # download the prebuilt Mathlib
lake build                             # Spec, Challenge, DLR, Solution
lake env lean scripts/PrintAxioms.lean # every theorem: [propext, Classical.choice, Quot.sound]
lake comparator --config comparator.json   # prints: Your solution is okay!
```

`lake comparator` (built into Lean >= 4.35) checks that each theorem in
`Solution` has exactly the statement of its namesake in `Challenge`, that its
proof uses only the permitted axioms (`propext`, `Classical.choice`,
`Quot.sound`), and that the proof is accepted by the kernel. On Linux (CI)
this runs in a sandbox; on other systems, `--inadvisably-no-sandbox` disables
the sandbox only (statement and axiom checks still run). With `--paranoid`,
Lean additionally replays the export through `lean4lean`, `nanoda`,
`con-leche` and `con-ron`.

Verification snapshot (2026-12-19, Windows, Lean 4.37.0):

| item | result |
|---|---|
| `lake build` | passes, 18,466 jobs, zero `sorry` outside `Challenge.lean` |
| statements | 28 theorems in `Challenge.lean`; Comparator matches each against the library theorem of the same name |
| axioms | `[propext, Classical.choice, Quot.sound]` for every headline theorem |
| `lake comparator --paranoid` | `Your solution is okay!` — 6 independent kernels accept |
| `grep -rn sorry DLR/ Spec.lean` | 0 hits |

### What is formalized

| Paper statement | Lean theorem (`lean/Challenge.lean`) |
|---|---|
| Non-extensionality of the first distinction | `DLR.not_extensional` |
| R1, fixed-name form: `Matching ∧ InternalsHaveEdges ∧ Acyclic ↔ Reachable` | `DLR.constructible_iff` |
| R1, isomorphism form: isomorphic to a reachable endpoint | `DLR.constructible_iso` |
| Embeddability = `Stage` (inherited conditions) | `DLR.embeddable_iff_stage` |
| R3: minimal host with `⌈k/2⌉` difference edges | `DLR.r3_host`, `DLR.r3_exists` |
| R4: lower bound on any embedding's energy | `DLR.lower_bound` |
| R4: the host attains the closed form | `DLR.energy_host` |
| R4: `rawLen X = ⌈k/2⌉ + |E_L| + Σ|ι|`; constructible corollary | `DLR.min_raw_length`, `DLR.min_raw_length_constructible` |
| R2: two non-`D₁` instances commute or are blocked | `DLR.r2_commute` |
| A.9 prop. 7(i): extension order reflexive, transitive | `DLR.extends_order` |
| A.9 prop. 7(ii): every network has a proper extension | `DLR.exists_proper_extension` |
| A.9 prop. 8(i): link/internal facts persist | `DLR.extends_persist` |
| A.9 prop. 8(ii): no final link list between two terms | `DLR.not_final_links` |
| B.1: order types of ℕ, ℤ, ℚ, ℝ | `DLR.nat_order_type`, `int_order_type`, `rat_order_type`, `real_order_type` |
| B.2: integer and rational pair constructions, density | `DLR.int_pair_equiv`, `int_pair_class`, `rat_pair_equiv`, `rat_pair_order` |
| B.3: `√2` irrational; `ℚ` not complete | `DLR.sqrt2_no_coprime_pair`, `sqrt2_irrational_and_rat_not_complete` |
| B.4: Dedekind cuts complete | `DLR.dedekind_rational_cut`, `dedekind_complete` |
| B.5: `ℂ` not an ordered field | `DLR.complex_not_ordered_field` |

Additional proved (not in the paper's main table): monotonicity statements
(`Extends`, subset lemmas), the `relabel` isomorphism theory, and concrete
`Nat`-models of the Chapter 4 generating networks (`lineNet`, `axisNet`,
`axisPosNet`, `gridNet`, `tickNet`, `twoNet`), with `energy` equal to the
book's step count (`by decide`).

### Scope notes (honest limits)

* The formalization covers the mathematical core of the paper (R1–R4), the
  A.9 results 7(i)(ii) and 8(i)(ii), and Appendix B's number-system results
  (order types, pair constructions, `√2`, Dedekind cuts, non-orderability of
  `ℂ`).  Not formalized: A.9 7(iii)(iv), propositions 9–10 (dimensions,
  Buckingham π), the Appendix B.6 step-count table, and the book's other
  chapter-4 categories.
* `Infinite Name` is a typeclass hypothesis on theorems that construct fresh
  names (R3, R4, A.9); it is satisfied by `Nat` and by every infinite name supply.
* R2 is stated with fixed output names (the "same endpoint" form): both
  orders are valid and equal as networks, not merely isomorphic.
* R1 is proved both for a fixed name supply (`Reachable`) and for isomorphism
  classes (`constructible_iso`).

## Repository structure

```
paper/DLR.md            reader's edition with proof outlines
paper/main.tex          full typeset preprint source
check/                  executable reference implementation (Python 3.11+, no dependencies)
  dlr.py                networks, subnetworks, cl, rank, the five operations, decision procedure
  isocanon.py           canonical form for isomorphism (colour refinement + individualisation)
  ops.py                operation instances, cost, construction A2, embedding
  search.py             breadth-first enumeration of reachable networks modulo isomorphism
  trim.py               the trimming construction behind R3
  closed_form.py        checks the general closed form (R4) against exhaustive search
  linear_time.py        cross-checks the linear-time A1 (topological sort) against the old scan
  check.py              per-result verification, prints a pass/fail log
  test_iso.py           self-test of the isomorphism oracle against brute force
lean/                   Lean 4 formalization (Lean 4.37.0, Mathlib v4.37.0)
  Spec.lean             definitions only (trusted meanings)
  Challenge.lean        theorem statements with `sorry` (trusted claims)
  Solution.lean         proves the statements of Challenge.lean
  DLR.lean, DLR/        proof library (Steps, R1, R3)
  scripts/PrintAxioms.lean  `#print axioms` audit
  comparator.json       lake comparator configuration
.github/workflows/ci.yml  runs Python checks and the Lean build/comparator on every push
```

## Reproducing

```bash
python check/check.py all 6      # 42 checks, ~70 s; writes nothing
python check/test_iso.py 1500    # 1500 isomorphic pairs + 1500 perturbations vs brute force
python check/closed_form.py 220  # general closed form vs exhaustive search
python check/linear_time.py      # 10,434 reachable + 3,000 random: A1 linear vs old scan, 0 mismatches
```

The checker enumerates all networks reachable within
`|V| ≤ 5, |E_D| ≤ 3, |E_L| ≤ 4, ≤ 3 internals of ≤ 2 terms, derivation length ≤ 6`
— 10,434 isomorphism classes — and then tests each result on them. Bounds are stated in the log;
nothing outside them is claimed.

## What this is not

- It is **not** a formalization of the book's philosophy. It is the mathematical core of one
  appendix: a generation system, four theorems about it, and a machine check.
- It is **not** a new characterization of hereditarily finite sets. R1 is a variant of the
  Mostowski–Aczel correspondence with an extra pairing constraint and subgraph-valued internals;
  see `paper/DLR.md` §6 for the relation to the literature and §7 for where the result sits
  (monotone rewriting, hyperedge replacement, general graph rewriting, the Gödel/Turing boundary).
- It is **not** a formalization of the book's philosophy. The Lean layer (`lean/`) is a
  machine-checked proof of the same mathematical results stated in `paper/`; `Spec.lean`
  contains definitions only and `Challenge.lean` is the trusted list of what is claimed.

## Preprint

The paper is archived on Zenodo: **DOI [10.5281/zenodo.24964382](https://doi.org/10.5281/zenodo.24964382)** (concept DOI, always
resolves to the latest version). PDF: [`paper/main.pdf`](paper/main.pdf); source: `paper/main.tex`.

## Citing

```
@misc{DLR2026,
  author       = {Chen, Tingxuan},
  title        = {Constructibility and minimum derivation length in {DLR} networks},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24964382},
  url          = {https://github.com/shenhunyan/dlr-networks}
}
```

## License

Code: MIT. Text and figures: CC BY 4.0.
