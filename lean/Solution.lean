import DLR

/-!
# DLR — solution module

Every theorem of `Challenge.lean` is proved in the library `DLR`.  Because the
statements above are definitionally equal to the corresponding library
theorems (same names, same types — `Challenge.lean` imports `Spec.lean` alone,
`DLR.lean` imports both `Spec.lean` and the proof development), `lake comparator`
checks that each library proof has exactly the type stated in `Challenge.lean`,
uses only the permitted axioms, and is accepted by the kernel.
-/

-- The proofs are the theorems of the `DLR` library; see `Challenge.lean` for the statements.
