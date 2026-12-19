# Contributing

Two kinds of contribution are welcome.

**Lean layer.** `lean/Challenge.lean` is the trusted statement list and `lean/Spec.lean` the
trusted definitions; both are fixed unless the paper changes. The proof library `lean/DLR/`
may be refactored as long as `lake build` and `lake comparator --config comparator.json`
still pass. When the paper gains a theorem, add its statement to `lean/Challenge.lean`
(with `sorry`) and its proof to `lean/DLR/`, then check:

```bash
cd lean
lake build
lake env lean scripts/PrintAxioms.lean
lake comparator --config comparator.json
```

**Extending the machine check.** Raise the bounds in `check/search.py` (`Caps`), or add structures
to `check/check.py:target_nets`. Every new result should come with (i) a statement in
`paper/DLR.md`, (ii) a check in `check/check.py`, (iii) a line in `STATUS.md`, and
(iv) a Lean statement in `lean/Challenge.lean` (with `sorry`) and its proof in `lean/DLR/`.

Style: theorems are stated in the paper first, then checked, then formalised. A result that exists
only as code is not a result.
