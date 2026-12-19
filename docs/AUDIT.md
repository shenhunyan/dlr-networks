# Audit record — 2026-12-19

Environment: Windows, Lean `4.37.0` (`x86_64-w64-windows-gnu`, commit
`8ace68f13a4e75a6379035dc8cb6366221ca8c1d`), Mathlib `v4.37.0`, Lake
5.0.0-src. Working directory `lean/` unless stated.

Nothing in this file is needed to trust the proofs; it records what was run.

**Revision audited:** `aec7969` (fix of A.9 8(i)/8(ii) statements: `extends_persist`
gains endpoint preservation, `not_final_links` requires the new link to have
endpoints `{x, y}`).  All four commands below were re-run on this revision;
the outputs and hashes in this file are from that run.

## 1. Build

```
$ lake build
...
Build completed successfully (18466 jobs).
```

`Challenge.lean` emits 28 warnings `declaration uses 'sorry'` — one per
claimed theorem, by design. No other file emits a `sorry` warning. Zero
errors.

## 2. No `sorry` in the proof layer

```
$ grep -rnE "sorry|admit|native_decide|^axiom |unsafe |implemented_by" DLR/ Spec.lean Solution.lean DLR.lean
(no output)
```
(`grep -c "^  sorry$" Challenge.lean` → 28, one per theorem.)

No `native_decide`, no `axiom` declaration, no `unsafe` and no
`implemented_by` occur in the project. `by decide` proofs (`energy_*`)
depend only on `[propext, Quot.sound]`.

## 3. Axiom audit

```
$ lake env lean scripts/PrintAxioms.lean
'DLR.not_extensional' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.WF_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.matching_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.ihe_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.acyclic_preserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.reachable_conditions' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.constructible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.constructible_iso' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.embeddable_iff_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.r3_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.r3_host' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.energy_host' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.min_raw_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.min_raw_length_constructible' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.r2_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.exists_proper_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.not_final_links' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.energy_lineNet' depends on axioms: [propext, Quot.sound]
'DLR.energy_axisNet' depends on axioms: [propext, Quot.sound]
'DLR.energy_axisPosNet' depends on axioms: [propext, Quot.sound]
'DLR.energy_gridNet' depends on axioms: [propext, Quot.sound]
'DLR.energy_tickNet' depends on axioms: [propext, Quot.sound]
'DLR.nat_order_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.int_order_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.rat_order_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.real_order_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.int_pair_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.int_pair_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.rat_pair_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.rat_pair_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.sqrt2_no_coprime_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.sqrt2_irrational_and_rat_not_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.dedekind_rational_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.dedekind_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.complex_not_ordered_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.extends_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'DLR.extends_persist' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Only Lean's three standard axioms appear.

## 4. Comparator (statement match, axiom check, kernel replay)

`comparator.json` names all 28 statements of `Challenge.lean`:

```
$ lake comparator --config comparator.json --inadvisably-no-sandbox
...
Exporting #[..., DLR.not_extensional, DLR.constructible_iff, ..., DLR.not_final_links, ...] from Solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

On Windows `lake comparator` cannot use its Linux sandbox, hence
`--inadvisably-no-sandbox`; the statement-comparison, permitted-axiom and
kernel-replay checks all still ran. On Linux (CI) the same command runs without
the flag, inside `bwrap`.

## 5. Independent kernels (`--paranoid`)

```
$ lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 15335 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: accepted 15338 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: accepted 15338 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

Six kernels (Lean default, Lean paranoid, lean4lean, nanoda, con-leche,
con-ron) accept all 28 theorems.

## 6. Statement inventory

`Challenge.lean`: 28 theorems, each `:= by sorry`.
`Solution.lean`: no statements of its own; it imports `DLR`, whose theorems
carry the module-qualified names `DLR.<name>` and have exactly the
`Challenge.lean` types, so Comparator matches each theorem by name.

## 7. File hashes (SHA-256)

Hashes of the files as shipped in this directory (see `docs/REVIEW.md` §1 for
the copy in `lean/`):

- `lean/Challenge.lean` — `14a3a9435abe7c5f50f5812e8be60390666c346121982128016439b48eaebac1`
- `lean/DLR.lean` — `11ad77ceeaf9e76e6025e4a2115dcd3773cece489a32ec66c7912f5e1bdb0afb`
- `lean/DLR/R1.lean` — `3aec1633a0c86c732149f7551f96d6c5cf36408e70aa4a85629b7938a8e09f95`
- `lean/DLR/R3.lean` — `4d20d8a9d268c28c3174d8d7fd9f14faf09b30ab71c03a9edf9d288ee5982fee`
- `lean/DLR/Steps.lean` — `b31c7c9f815442a46d27c064ff2ddbe19e2b068f633c49d350c3e610d9cb0510`
- `lean/Solution.lean` — `22903a91d76968f5043191938d27a9334b17d4d00e89d9273c80e19c1bf5e8aa`
- `lean/Spec.lean` — `afc1caa1aeda32cd475d5eac8ce7a600bb1c3db182c841eeeb335bcadb50dba6`
- `lean/comparator.json` — `68546d651d4ed18304b8b216019fb3d76419e8e8033fbb7bafb98803d26a330b`
- `lean/lake-manifest.json` — `3fdeb81c2dbce95088e29bb73f448b90d1d446237113c0915904f7aa94da9af2`
- `lean/lakefile.toml` — `a156df778b25e324396ced0658c5bdf8f23c6b8b1f2f036a9c6acee24ee1ba6e`
- `lean/lean-toolchain` — `32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e`
- `lean/scripts/PrintAxioms.lean` — `4b464808b65babd4097998d8c460d3c3f5d7895e907b20ce4551187a90462584`

Line counts: `Spec.lean` 336, `Challenge.lean` 239, `Solution.lean` 14,
`DLR.lean` 2, `DLR/Steps.lean` 1066, `DLR/R1.lean` 1463, `DLR/R3.lean` 4570.

## 8. CI run on the audited revision

GitHub Actions run `50467706398` on `aec7969` (Linux, `ubuntu-latest`):
`lean` job 2m26s, `check` job 1m27s, both passed; comparator ran without
`--inadvisably-no-sandbox` (bubblewrap present on Linux) and printed
`Your solution is okay!`.
