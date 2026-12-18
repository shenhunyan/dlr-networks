# Lean layer

Status: **definitions and statements compile; proofs are not formalized**.

`DLR/Statements.lean` contains complete definitions (nets, subnetworks, `cl`, the five rules,
derivations, isomorphism, embedding) and the statements corresponding to the paper.  It uses only
core `Init`, with no Mathlib dependency, so it builds with a stock Lean 4 toolchain.  It was compiled
with Lean **4.19.0**:

```bash
lean -R . -o <out>/DLR/Statements.olean DLR/Statements.lean   # exit 0, only "sorry" warnings
```

The five theorem declarations (`characterization`, `commutation`, `witness_and_closed_form`,
`cost_closed_form`, `not_extensional`) are still closed by `sorry`.  `#print axioms
DLR.characterization` reports `[propext, sorryAx]`; this is a skeleton, **not** a machine-checked
formalization, and must not be cited as one.

`lake build` was not verifiable in this Windows environment: Lake crashes with an access violation
(`0xC0000409`, exit `127` / `3221226356`) even on a trivial test package with a matching Lake
version.  The direct `lean` command above is what was actually run and verified; it is equivalent to
compiling the module.  On a working Linux/macOS toolchain, `lake build` should work with the
included `lakefile.lean` and `lean-toolchain` (`leanprover/lean4:v4.19.0`).

Next steps: replace the five `sorry`s following §2–§5 of `paper/DLR.md` and the proof plan in
`07_修改备份快照/…/DLR_形式规格_机检报告_2026-12-08.md` §8.
