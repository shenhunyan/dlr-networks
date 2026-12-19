# Repository naming, description and topics (proposal)

This file lists the exact GitHub / Zenodo metadata for the repository, and
why each field is set that way. **Applied on 2026-12-19** (option A):
repository renamed to `dlr-networks`, description and topics updated,
homepage set to the Zenodo DOI.

## Before the change (as of 2026-12-19 morning)

| Field | Value |
|---|---|
| Repository name | `dlr-formal` (renamed to `dlr-networks`) |
| Description | `A three-operation generation system for finite networks: four results with mathematical proofs, a linear-time constructibility test, and bounded exhaustive checks.` |
| Topics | `decidability`, `distinction-linking-recursion`, `formal-ontology`, `graph-rewriting`, `structured-sets`, `well-founded` |

The name does not say what "DLR" is, and the description never says "Lean 4",
"formalization", or "constructibility" — the words a reader would search for.

## Proposal

### Name (pick one)

| Option | Name | Why |
|---|---|---|
| A (recommended) | `dlr-networks` | Matches the paper title ("DLR networks"); short; keeps the existing DLR identity; description carries the expansion. |
| B | `distinction-linking-recursion` | Self-explanatory, unique; no acronym needed; longer URL. |
| C | keep `dlr-formal` | No URL change; all discoverability moved into description + topics + README. |

GitHub redirects the old repository URL after a rename (Web and git), so
existing citations to `shenhunyan/dlr-formal` keep resolving. **Chosen: option A.**

### Description (one sentence, under 350 characters)

```
Distinction–Linking–Recursion (DLR) networks: a decidable generation system for
finite structured sets — exact constructibility, minimum derivation length,
commutation, proofs, executable checker, and a complete Lean 4 formalization.
```

Plain ASCII variant (if en-dashes are unwanted):

```
Distinction-Linking-Recursion (DLR) networks: a decidable generation system for finite structured sets - exact constructibility, minimum derivation length, commutation, proofs, executable checker, and a complete Lean 4 formalization.
```

### Topics (max 20; use these 9)

`lean4` · `formal-mathematics` · `mathlib` · `graph-rewriting` ·
`decidability` · `constructibility` · `hereditarily-finite-sets` ·
`formal-ontology` · `rewriting-systems`

(The first two plus `graph-rewriting`, `decidability`, `formal-ontology` are
already used by existing repos, so they are browsable; `constructibility` and
`rewriting-systems` match the paper's terms. GitHub search matches name,
description, topics and README.)

### Homepage

Leave empty, or point at the Zenodo DOI
`https://doi.org/10.5281/zenodo.24964382`.

### Zenodo keywords (takes effect on the next version, e.g. v0.5.1)

Keep the existing eight and add:
`DLR networks`, `distinction linking recursion`, `constructibility`,
`commutation`, `derivation length`, `finite networks`, `Lean 4`,
`formalization`, `Mathlib`, `machine-checked proof`.

(`CITATION.cff` in this folder already carries this extended list.)

### README title (already updated in this snapshot)

`DLR networks — exact generation, minimum derivation length, and a
machine-checked proof`, followed by a bold subtitle, a "what to search for"
table, and the relation to the book *Concept and Existence* (《概念与存在》).

## Commands (run after the name is chosen; requires `gh` login)

```bash
gh repo edit shenhunyan/dlr-networks \
  --description "Distinction-Linking-Recursion (DLR) networks: a decidable generation system for finite structured sets - exact constructibility, minimum derivation length, commutation, proofs, executable checker, and a complete Lean 4 formalization." \
  --add-topic lean4,formal-mathematics,mathlib,graph-rewriting,decidability,constructibility,hereditarily-finite-sets,formal-ontology,rewriting-systems \
  --homepage "https://doi.org/10.5281/zenodo.24964382"

# Rename only if option A or B is chosen:
gh repo rename dlr-networks --repo shenhunyan/dlr-formal --yes   # done 2026-12-19
# gh repo rename distinction-linking-recursion --repo shenhunyan/dlr-formal --yes   # option B (not used)
```

After a rename, `CITATION.cff`'s `repository-code` and the README's self
references need the new URL (GitHub redirects old URLs, but the metadata
should be exact).
