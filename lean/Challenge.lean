import Spec

/-!
# DLR — trusted statement layer (statements only)

This file states, in one place, every theorem the formalization claims.
Each theorem is stated with `sorry` in place of its proof.  The proofs live
in the untrusted library `DLR/` and are checked against exactly these
statements by Lean's kernel (and by `lake comparator`).

Read `Spec.lean` for all definitions these statements speak about; it
imports Mathlib and nothing else.  Nothing in this file imports the proof
library.

The numbering follows *Constructibility and minimum derivation length in DLR
networks* (v0.5.0).
-/

namespace DLR

/-! ## Non-extensionality of the first distinction -/

/-- `D₁` produces two distinct terms with the same members (none): the class is
not the class of hereditarily finite sets. -/
theorem not_extensional :
    ∃ N : Net Nat, WF N ∧ ∃ x y, x ∈ N.V ∧ y ∈ N.V ∧ x ≠ y ∧
      (∀ z, mem N z x ↔ mem N z y) := by
  sorry

/-! ## R1: exact generation -/

/-- **R1 (fixed-name form).** A well-formed finite network is reachable from
the empty network by legal steps iff (a) difference edges match the terms
without internals, (b) every internal subnetwork has an edge, and (c) membership
is acyclic. -/
theorem constructible_iff {Name : Type} [DecidableEq Name] {N : Net Name} (hN : WF N) :
    (Matching N ∧ InternalsHaveEdges N ∧ Acyclic N) ↔ Reachable N := by
  sorry

/-- **R1 (isomorphism form).** A well-formed network is isomorphic to a
reachable endpoint iff the three conditions hold. -/
theorem constructible_iso {Name : Type} [DecidableEq Name] (N : Net Name) (hN : WF N) :
    (Matching N ∧ InternalsHaveEdges N ∧ Acyclic N) ↔
      ∃ (M : Net Name) (e : Name ≃ Name), WF M ∧ Reachable M ∧ relabel e M = N := by
  sorry

/-! ## R3: constructing a minimal host -/

/-- A well-formed network is embeddable iff it satisfies the inherited
conditions `Stage`. -/
theorem embeddable_iff_stage {Name : Type} [DecidableEq Name] [Infinite Name] {X : Net Name}
    (hX : WF X) : Embeddable X ↔ Stage X := by
  sorry

/-- **R3.** Every embeddable network embeds into a constructible host whose
difference edges number `⌈k/2⌉`, where `k` is the number of its terms with
empty internals. -/
theorem r3_host {Name : Type} [DecidableEq Name] [Infinite Name] {X : Net Name}
    (hX : WF X) (he : Embeddable X) :
    ∃ H, Reachable H ∧ Emb id X H ∧
      H.ED.card = ceilHalf (zeroIota X).card ∧ H.EL = X.EL ∧ H.iota = X.iota := by
  sorry

/-- Existence form of R3 for a network satisfying `Stage`: a host with all
unmatched terms paired up, adding exactly `extraEdges X` difference edges. -/
theorem r3_exists {Name : Type} [DecidableEq Name] [Infinite Name] {X : Net Name}
    (hX : Stage X) :
    ∃ H, Stage H ∧ unmatched H = ∅ ∧ Emb id X H ∧
      H.ED.card = X.ED.card + extraEdges X ∧ H.EL = X.EL ∧ H.iota = X.iota := by
  sorry

/-! ## R4: minimum raw length -/

/-- **R4 lower bound.** For any embedding into a well-formed network whose
difference edges form a matching, the host's energy is at least
`⌈k/2⌉ + |E_L(X)| + Σ_x |ι_X(x)|`. -/
theorem lower_bound {Name : Type} [DecidableEq Name] {X N : Net Name} {f : Name → Name}
    (hN : WF N) (hmN : Matching N) (hf : Emb f X N) :
    ceilHalf (zeroIota X).card + X.EL.card + (∑ x ∈ X.V, (X.iota x).card) ≤ energy N := by
  sorry

/-- The energy of the R3 host equals the claimed closed form. -/
theorem energy_host {Name : Type} [DecidableEq Name] [Infinite Name] {X : Net Name}
    (hX : WF X) (he : Embeddable X) :
    ∃ H, Reachable H ∧ Embeds X H ∧
      energy H = ceilHalf (zeroIota X).card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  sorry

/-- **R4.** For every embeddable network,
`|X|₀ = ⌈k/2⌉ + |E_L(X)| + Σ_x |ι_X(x)|`. -/
theorem min_raw_length {Name : Type} [DecidableEq Name] [Infinite Name] {X : Net Name}
    (hX : WF X) (he : Embeddable X) :
    rawLen X = ceilHalf (zeroIota X).card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  sorry

/-- For a constructible target the closed form reduces to
`|E_D| + |E_L| + Σ_x |ι_X(x)|`. -/
theorem min_raw_length_constructible {Name : Type} [DecidableEq Name] [Infinite Name]
    {X : Net Name} (hX : WF X) (hR : Reachable X) :
    rawLen X = X.ED.card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  sorry

/-! ## R2: commutation -/

/-- **R2.** Two distinct valid rule instances with disjoint outputs, excluding
`D₁`, either form a blocked pair of attachments (then either first step
invalidates the other), or both orders are valid and give the same network. -/
theorem r2_commute {Name : Type} [DecidableEq Name] {N : Net Name} (hWF : WF N)
    {op1 op2 : Op Name} (h1 : op1.Valid N) (h2 : op2.Valid N)
    (hnd1 : ∀ a b d, op1 ≠ Op.d1 a b d) (hnd2 : ∀ a b d, op2 ≠ Op.d1 a b d)
    (hneq : op1 ≠ op2) (hdisj : Disjoint op1.outputs op2.outputs) :
    (Blocked N op1 op2 ∧ ¬ (op2.Valid (op1.net N)) ∧ ¬ (op1.Valid (op2.net N))) ∨
    (¬ Blocked N op1 op2 ∧ op2.Valid (op1.net N) ∧ op1.Valid (op2.net N) ∧
      op2.net (op1.net N) = op1.net (op2.net N)) := by
  sorry

/-! ## Extension order (Appendix A.9, propositions 7(ii) and 8(ii)) -/

/-- Every finite network has a proper extension. -/
theorem exists_proper_extension {Name : Type} [DecidableEq Name] [Infinite Name] (N : Net Name) :
    ∃ N', Extends N N' ∧ N' ≠ N := by
  sorry

/-- A.9 proposition 8(ii): given any two terms `x, y` of a reachable network,
some proper extension adds a new link edge whose endpoints are exactly `x` and `y`. -/
theorem not_final_links {Name : Type} [DecidableEq Name] [Infinite Name] {M : Net Name}
    (hM : WF M) (hR : Reachable M) {x y : Name} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    ∃ N : Net Name, Extends M N ∧ N ≠ M ∧
      ∃ l, l ∉ M.EL ∧ l ∈ N.EL ∧ N.endL l = ({x, y} : Multiset Name) := by
  sorry

/-! ## Appendix B: number systems

Statements for Appendix B of the book: order types, the integer and rational
constructions, irrationality of `√2`, Dedekind cuts, and the non-orderability
of `ℂ`.  Definitions (`Discrete`, `Complete`, `IntRel`, `RatRel`, `RatPairLt`,
`DedekindCut`, `CutLe`, `cutUnion`) are in `Spec.lean`.
-/

/-- A.9 proposition 7(i): the extension order is reflexive and transitive. -/
theorem extends_order {Name : Type} [DecidableEq Name] :
    (∀ N : Net Name, Extends N N) ∧
    (∀ M N K : Net Name, Extends M N → Extends N K → Extends M K) := by
  sorry

/-- A.9 proposition 8(i): link edges and their endpoints, internal entries, and
difference edges and their endpoints, all persist in every extension. -/
theorem extends_persist {Name : Type} [DecidableEq Name] {M N : Net Name}
    (hWF : WF M) (h : Extends M N) :
    (∀ e ∈ M.EL, e ∈ N.EL) ∧ (∀ x, M.iota x ⊆ N.iota x) ∧ (∀ e ∈ M.ED, e ∈ N.ED) ∧
      (∀ e ∈ M.EL, M.endL e = N.endL e) ∧ (∀ e ∈ M.ED, M.endD e = N.endD e) := by
  sorry

/-- B.1: `ℕ` has order type ω: a least element, no greatest element, discrete. -/
theorem nat_order_type : Discrete ℕ ∧ (∃ m : ℕ, ∀ n : ℕ, m ≤ n) ∧
    (∀ M : ℕ, ∃ n : ℕ, M < n) := by
  sorry

/-- B.1: `ℤ` is discrete and has no endpoints. -/
theorem int_order_type : Discrete ℤ ∧ (∀ a : ℤ, ∃ b : ℤ, b < a) ∧
    (∀ a : ℤ, ∃ b : ℤ, a < b) := by
  sorry

/-- B.1: `ℚ` is dense and has no endpoints. -/
theorem rat_order_type : DenselyOrdered ℚ ∧ (∀ a : ℚ, ∃ b : ℚ, b < a) ∧
    (∀ a : ℚ, ∃ b : ℚ, a < b) := by
  sorry

/-- B.1: `ℝ` is complete, dense, and has no endpoints. -/
theorem real_order_type : Complete ℝ ∧ DenselyOrdered ℝ ∧
    (∀ a : ℝ, ∃ b : ℝ, b < a) ∧ (∀ a : ℝ, ∃ b : ℝ, a < b) := by
  sorry

/-- B.2: `(a, b) ~ (c, d) ↔ a + d = b + c` is an equivalence relation on `ℕ × ℕ`. -/
theorem int_pair_equiv : Equivalence IntRel := by
  sorry

/-- B.2: the class of `(a, b)` is determined by the integer `a - b`, and every
integer arises. -/
theorem int_pair_class : (∀ k : ℤ, ∃ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = k) ∧
    (∀ p q : ℕ × ℕ, IntRel p q ↔ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2) ∧
    (∀ p : ℕ × ℕ, ∀ a : ℕ, IntRel p (a, a) ↔ p.1 = p.2) := by
  sorry

/-- B.2: rational pairs with nonzero denominator form an equivalence relation
for `p s = r q`, and every rational arises from one pair. -/
theorem rat_pair_equiv :
    (∀ p : ℤ × ℤ, p.2 ≠ 0 → RatRel p p) ∧
    (∀ p q : ℤ × ℤ, RatRel p q → RatRel q p) ∧
    (∀ p q r : ℤ × ℤ, p.2 ≠ 0 → q.2 ≠ 0 → r.2 ≠ 0 →
      RatRel p q → RatRel q r → RatRel p r) ∧
    (∀ p q : ℤ × ℤ, p.2 ≠ 0 → q.2 ≠ 0 → (RatRel p q ↔ (p.1 : ℚ) / p.2 = (q.1 : ℚ) / q.2)) ∧
    (∀ r : ℚ, ∃ p : ℤ × ℤ, p.2 ≠ 0 ∧ (p.1 : ℚ) / p.2 = r) := by
  sorry

/-- B.2: the order on positive-denominator pairs `p/q < r/s ↔ p s < r q` is
compatible with the equivalence and dense: the mediant lies strictly between. -/
theorem rat_pair_order :
    (∀ p p' q q' : ℤ × ℤ, 0 < p.2 → 0 < p'.2 → 0 < q.2 → 0 < q'.2 →
      RatRel p p' → RatRel q q' → (RatPairLt p q ↔ RatPairLt p' q')) ∧
    (∀ p r q s : ℤ, 0 < q → 0 < s → (p : ℚ) / q < (r : ℚ) / s →
      (p : ℚ) / q < ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) ∧
        ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) < (r : ℚ) / s) := by
  sorry

/-- B.3: no coprime pair of natural numbers with nonzero second component
satisfies `p² = 2q²`. -/
theorem sqrt2_no_coprime_pair : ∀ p q : ℕ, q ≠ 0 → Nat.Coprime p q → p ^ 2 ≠ 2 * q ^ 2 := by
  sorry

/-- B.3: `√2` is irrational; `{x ∈ ℚ : x² < 2}` is bounded above but has no
least upper bound in `ℚ`; hence `ℚ` is not complete. -/
theorem sqrt2_irrational_and_rat_not_complete :
    Irrational (Real.sqrt 2) ∧
    (∀ x : ℚ, x ^ 2 < 2 → x ≤ 2) ∧
    (¬ ∃ M : ℚ, IsLUB {x : ℚ | x ^ 2 < 2} M) ∧
    ¬ Complete ℚ := by
  sorry

/-- B.4: every rational number gives a Dedekind cut `{x : ℚ | x < r}`. -/
theorem dedekind_rational_cut (r : ℚ) :
    ∃ c : DedekindCut, c.A = {x : ℚ | x < r} := by
  sorry

/-- B.4: the Dedekind cuts are complete: every nonempty bounded-above family
has a least upper bound, given by the union of lower parts. -/
theorem dedekind_complete (s : Set DedekindCut) (hne : s.Nonempty)
    (hbdd : ∃ u : DedekindCut, ∀ c ∈ s, CutLe c u) :
    ∃ l : DedekindCut, l.A = cutUnion s ∧ (∀ c ∈ s, CutLe c l) ∧
      (∀ u : DedekindCut, (∀ c ∈ s, CutLe c u) → CutLe l u) := by
  sorry

/-- B.5: `ℂ` admits no linear order making it a strictly ordered ring: it is
not an ordered field. -/
theorem complex_not_ordered_field :
    ¬ ∃ L : LinearOrder ℂ, @IsStrictOrderedRing ℂ _ L.toPartialOrder := by
  sorry

end DLR
