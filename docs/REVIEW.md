# Review guide for an external checker

This directory (`dlr-release/`) is a snapshot of the public repository
`shenhunyan/dlr-networks` (formerly `shenhunyan/dlr-networks`; GitHub redirects
the old URL) as of the publication of the Lean 4 formalization. A reviewer
(human or another AI) can check this copy independently.

## 1. What changed relative to the previous public main

Nothing in the Python/paper layers changed. The Lean layer is new:

| Path | Status | Role |
|---|---|---|
| `lean/Spec.lean` | new | **Trusted definitions only.** No theorem, no proof, no `sorry`. Imports Mathlib alone. |
| `lean/Challenge.lean` | new | **Trusted statements.** The 28 claimed theorems, each `:= by sorry`. Imports `Spec` alone. |
| `lean/DLR.lean`, `lean/DLR/Steps.lean`, `lean/DLR/R1.lean`, `lean/DLR/R3.lean` | new | **Untrusted proof library.** No `sorry`. |
| `lean/Solution.lean` | new | Imports the library; `lake comparator` matches it against `Challenge.lean`. |
| `lean/scripts/PrintAxioms.lean` | new | `#print axioms` audit for all headline theorems. |
| `lean/comparator.json` | new | `lake comparator` configuration (28 theorems, permitted axioms). |
| `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/lake-manifest.json` | new | Pins Lean `v4.37.0` and Mathlib `v4.37.0`. |
| `docs/STATEMENTS.md` | new | Paper → Lean statement table, fidelity notes, definitions reading guide. |
| `docs/AUDIT.md` | new | What was run, the exact outputs, file hashes. |
| `docs/REVIEW.md` | new | This file. |
| `README.md` | changed | New "Lean 4 formalization" section; repository structure; "What this is not". |
| `STATUS.md` | changed | Lean row now "verified"; Lean layer section; known gaps. |
| `CONTRIBUTING.md` | changed | Lean-layer instructions (the old `lean/DLR/Statements.lean` placeholder instructions were stale). |
| `.gitignore` | changed | `/lean/` removed; `.lake/` ignored instead. |
| `.github/workflows/ci.yml` | changed | New `lean` job: cache, build, axiom audit, comparator. |

Unchanged (byte-identical to the previous public main): `paper/`, `check/`,
`LICENSE`, `CITATION.cff` (except `repository-code` and added keywords),
`arxiv/`-related exclusions (still ignored and not present).

## 2. The trust boundary (why the layout is this shape)

Following `anthropics/formal-math` and `openai/math`, what a reader must read
is separated from what a machine checks:

```
Spec.lean        definitions, read by a human (336 lines, imports Mathlib only)
Challenge.lean   what is claimed, read by a human (28 theorems, `sorry` bodies)
Solution.lean    proves the claims; Comparator checks the statements match exactly
DLR/             proof code, ~7,100 lines, nobody needs to read it by hand
```

If you trust Lean's kernel and Mathlib, you only need to read `Spec.lean` and
`Challenge.lean` and agree that they state the paper's results. Everything
under `DLR/` is checked mechanically against those two files.

## 3. How to check it (from `lean/`)

Prerequisites: `elan` (Lean toolchain manager). The pinned toolchain is
`leanprover/lean4:v4.37.0`; `lake exe cache get` downloads the prebuilt Mathlib
(about 9 minutes on first run).

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/PrintAxioms.lean
lake comparator --config comparator.json
```

Expected results:

1. `lake build` → `Build completed successfully (18466 jobs)`; the only
   warnings of substance are 28 `declaration uses 'sorry'` lines in
   `Challenge.lean` (by design).
2. `PrintAxioms.lean` → every headline theorem reports
   `[propext, Classical.choice, Quot.sound]` (the `energy_*` `by decide`
   lemmas report `[propext, Quot.sound]`).
3. `lake comparator` → `Your solution is okay!`

Notes:

* On Linux, `lake comparator` runs inside a sandbox (bubblewrap). On Windows
  or macOS there is no sandbox and it exits with an error unless you add
  `--inadvisably-no-sandbox`; the statement-match, axiom and kernel checks
  still run. `--paranoid` additionally replays the export through lean4lean,
  nanoda, con-leche and con-ron; all six kernels accepted in the recorded run
  (`docs/AUDIT.md` §5).
* If your viewer/agent cannot build Mathlib, the files can still be read
  directly: `Spec.lean` and `Challenge.lean` are self-contained apart from
  Mathlib notation.

## 4. What to look for (reviewer's checklist)

1. **Statement fidelity.** Compare each of the 28 theorems in
   `Challenge.lean` with `paper/main.tex` and the table in
   `docs/STATEMENTS.md`. In particular:
   * R1: `constructible_iff` is the fixed-name form (`Reachable`), and
     `constructible_iso` is the "isomorphic to an endpoint" form; check that
     the paper's word "constructible" is exactly the second.
   * R2: does `r2_commute` say what Theorem 2 says? Note it excludes `D₁` on
     both sides, requires disjoint outputs and distinct instances, and its
     alternatives are (blocked ∧ both second steps invalid) or (not blocked ∧
     both orders valid ∧ equal nets). Check that this is the intended
     "same endpoint with names fixed" strengthening, not a weaker statement.
   * R3: `r3_host` states the existence of a constructible host with
     `H.ED.card = ⌈k/2⌉`, `H.EL = X.EL`, `H.iota = X.iota` and inclusion
     `Emb id X H`; `r3_exists` is the same for `Stage` targets with
     `extraEdges X = ⌈|unmatched X|/2⌉`. Check these match "witness of exactly
     minimal length" together with R4.
   * R4: `rawLen` is `sInf` over energies of reachable hosts. Check that
     `deriv_from_empty_length` (every derivation from empty to `N` has length
     `energy N`) justifies this, and that `lower_bound` quantifies over every
     embedding into a well-formed `Matching` network, not only the constructed
     host.
   * Non-extensionality: `not_extensional` says two distinct terms with the
     same members (none) exist in a well-formed `Nat`-network (`d1Net`).
   * A.9: `extends_order`, `exists_proper_extension`, `extends_persist`,
     `not_final_links` — check hypotheses (`Infinite Name`, `WF`, `Reachable`).
     `extends_persist` must carry the endpoint equalities (`endL`/`endD`
     unchanged on old edges), and `not_final_links` must give an extension
     with a new link **between the given terms** (`N.endL l = {x, y}`).
   * Appendix B: `nat_order_type`, `int_order_type`, `rat_order_type`,
     `real_order_type`, `int_pair_equiv`, `int_pair_class`, `rat_pair_equiv`,
     `rat_pair_order`, `sqrt2_no_coprime_pair`,
     `sqrt2_irrational_and_rat_not_complete`, `dedekind_rational_cut`,
     `dedekind_complete`, `complex_not_ordered_field` — check each against the
     appendix's wording, especially the definitions `Discrete`, `Complete`,
     `DedekindCut` (lower set with `lt_of_mem` and `no_max`, proper and
     nonempty) and `complex_not_ordered_field` (no linear order making `ℂ` a
     strictly ordered ring).
2. **Definition sanity.** Read `Spec.lean`: `WF` (three disjoint name sets,
   endpoints in `V`, internal-is-subnetwork, empty outside), `Stage`,
   `Matching`, `Acyclic`, `embeddable`, `rawLen`, `Op`, `Blocked`. Check none
   of these adds a hidden assumption that trivializes a theorem.
3. **Axiom / soundness hygiene.** No `axiom`, no `native_decide`, no `unsafe`,
   no `implemented_by`, no `sorry` outside `Challenge.lean`. Confirm with your
   own grep and with `PrintAxioms.lean`.
4. **Build reproducibility.** Pins: `lean/lean-toolchain` = `v4.37.0`,
   `lean/lakefile.toml` Mathlib `rev = "v4.37.0"`, `lean/lake-manifest.json`.
   `lake build` from a clean clone should be deterministic; `.lake/` is not
   shipped.
5. **Docs claims.** `README.md`, `STATUS.md`, `docs/AUDIT.md` should say
   nothing stronger than what the commands show (for example: "zero `sorry`
   outside `Challenge.lean`" is accurate; "R2 holds only up to isomorphism"
   would not be, since the same-net form is stronger).
6. **Deliberate limits** (stated in `README.md` and `docs/STATEMENTS.md`):
   no formalization of the chapter-4 categories beyond the `Nat` models of
   Table 4-1, no appendix A.10 dimensional analysis (propositions 9–10), no
   formalization of the paper's counting conventions, appendix B.6's
   step-count table is not formalized, and A.9 propositions 7(iii)(iv) are
   not covered. Check that these omissions are stated and not papered over.

## 5. Published state

The snapshot has been pushed to `shenhunyan/dlr-networks`. The repository was
renamed from `dlr-formal`, its description and topics were updated, and its
homepage points at the Zenodo DOI. No new Zenodo version is required for this
step (the paper v0.5.0 is unchanged); cite the paper DOI for the mathematics
and the GitHub commit for the Lean code.

Notes for maintenance:

* The `lean` CI job runs on GitHub's Linux runners with `lake comparator`'s
  bubblewrap sandbox; if the runner cannot download Mathlib in its time
  budget, cache the `.lake` directory or raise the job timeout.
* If the repository is renamed again, update `repository-code` in
  `CITATION.cff`, the README self-references and the BibTeX `url`.

## 6. Quick facts

* Lean: `v4.37.0`; Mathlib: `v4.37.0`.
* 28 theorems in `Challenge.lean`, each matched by Comparator against the library theorem of the same name.
* Proof library: 3 files, 7,099 lines (`Steps` 1,066, `R1` 1,463, `R3` 4,570).
* `Spec.lean`: 336 lines; `Challenge.lean`: 239 lines.
* 6 kernels accepted the solution in the recorded run.
* SHA-256 of every shipped Lean file: `docs/AUDIT.md` §7.
