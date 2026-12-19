# Paper statements → Lean declarations

This file maps every numbered statement of *Constructibility and minimum
derivation length in DLR networks* (v0.5.0) to its Lean counterpart, and
records, honestly, where the Lean statement differs from the paper's wording.

Trusted files: `lean/Spec.lean` (definitions) and `lean/Challenge.lean`
(statements). Everything under `lean/DLR/` is proof code.

## Statement table

| Paper | Informal statement | Lean declaration (in `DLR` namespace) |
|---|---|---|
| §1, non-extensionality remark | `D₁` gives two distinct terms with no members: the class is not that of hereditarily finite sets. | `not_extensional` |
| Thm 1 (R1), `\label{char}` | A finite network is constructible iff (a) difference edges match the terms with empty internals, (b) every internal has an edge, (c) membership is acyclic. "Constructible" = isomorphic to an endpoint of a legal derivation. | `constructible_iff` (fixed names: `Reachable`); `constructible_iso` (isomorphism form: `∃ M e, WF M ∧ Reachable M ∧ relabel e M = N`) |
| Thm 1, linear-time decision procedure | (a)–(c) are decidable in time linear in the explicit incidence size `S`. | **Not machine-checked as a complexity theorem**: only the paper's algorithm implemented and cross-checked in `check/linear_time.py` (10,434 + 3,000 cases, 0 mismatches). `constructible_iff` gives decidability of the three conditions, not a linear-time bound. |
| Thm 2 (R2) | Two distinct applicable non-`D₁` instances with disjoint fresh outputs commute up to isomorphism, unless both are attachments `R⁰(S,t)`, `R⁰(S′,t′)` with `t ∈ cl(S′)` and `t′ ∈ cl(S)`; then either first step blocks the other. With all output names fixed, the endpoint depends only on the multiset of instances applied. | `r2_commute` |
| Thm 3 (R3), `\label{witness}` | Every embeddable `X` has a witness host of minimal length: `⌈k/2⌉` distinctions, one linking step per link edge, one recursion per internal entry. | `embeddable_iff_stage` (embeddable ⇔ `Stage`), `r3_exists` (stage form, exact `extraEdges X = ⌈|unmatched X|/2⌉`), `r3_host` (host reachable, `H.ED.card = ⌈k/2⌉`, `H.EL = X.EL`, `H.iota = X.iota`) |
| Thm 4 (R4) | For every embeddable `X`, `|X|₀ = ⌈k/2⌉ + |E_L(X)| + Σ_x |ι(x)|`. For constructible `X`, `k = 2|E_D|`, so `|X|₀ = |E_D| + |E_L| + Σ_x |ι(x)|`. | `lower_bound` (any embedding into a well-formed network with `Matching` has `energy N ≥ ⌈k/2⌉ + |E_L| + Σ|ι|`), `energy_host` (the R3 host attains it), `min_raw_length` (`rawLen X = ...`), `min_raw_length_constructible` (`rawLen X = |E_D| + |E_L| + Σ|ι|`) |
| A.9 prop. 7(i) | The extension order ≤ is reflexive and transitive. | `extends_order` |
| A.9 prop. 7(ii) | Every network has a proper extension. | `exists_proper_extension` |
| A.9 prop. 8(i) | Facts true in `N` persist in every extension: link edges **with their endpoints**, internal entries, difference edges **with their endpoints**. | `extends_persist` |
| A.9 prop. 8(ii) | For any two terms `x, y` of a reachable network there is an extension containing an additional link edge **whose endpoints are `x` and `y`** (`N.endL l = {x, y}`). | `not_final_links` |
| B.1 order types | `ℕ` (ω, discrete), `ℤ` (discrete, no endpoints), `ℚ` (dense, no endpoints), `ℝ` (complete, dense, no endpoints). | `nat_order_type`, `int_order_type`, `rat_order_type`, `real_order_type` |
| B.2 integers | `(a,b) ~ (c,d) iff a+d = b+c` is an equivalence; classes are determined by `a-b`; every integer occurs. | `int_pair_equiv`, `int_pair_class` |
| B.2 rationals | `(p,q) ~ (r,s) iff ps = qr` (q,s ≠ 0) is an equivalence; every rational occurs; order on positive denominators is compatible and dense by the mediant. | `rat_pair_equiv`, `rat_pair_order` |
| B.3 √2 | No coprime pair with `q ≠ 0` has `p² = 2q²`; `√2` is irrational; `{x ∈ ℚ : x² < 2}` is bounded above by 2 with no lub; `ℚ` is not complete. | `sqrt2_no_coprime_pair`, `sqrt2_irrational_and_rat_not_complete` |
| B.4 Dedekind cuts | Every rational gives a cut `{x : ℚ | x < r}`; cuts are complete (the union of lower parts is the lub). | `dedekind_rational_cut`, `dedekind_complete` |
| B.5 ℂ | There is no linear order on `ℂ` making it a strictly ordered ring. | `complex_not_ordered_field` |

Additional theorems in the library (not in the paper's numbered list, proved
as supporting lemmas or as models):

| Item | Lean declaration |
|---|---|
| Well-formedness, matching, internal-edge, acyclicity are preserved by every step | `WF_step`, `matching_preserved`, `ihe_preserved`, `acyclic_preserved` |
| R1 necessity for reachable networks | `reachable_conditions` |
| Derivation length equals `energy` (`|E_D| + |E_L| + Σ|ι|`) | `deriv_from_empty_length`, `constructible_deriv_length` |
| Monotonicity under extension | `Extends`, `step_V_subset`, `step_ED_subset`, `step_EL_subset`, `step_iota_subset`, `step_mem_mono`, `extends_*_subset` |
| Relabeling/isomorphism lemmas | `relabel`, `relabel_WF`, `reachable_relabel`, `matching_relabel`, `ihe_relabel`, `acyclic_relabel_iff` |
| Chapter 4 generating networks on `Nat` (`d1Net`, `lineNet`, `axisNet`, `axisPosNet`, `gridNet`, `tickNet`, `twoNet`) | definitions + `energy_lineNet = 2`, …, `energy_tickNet = 6` (`by decide`) |

## Fidelity notes: where Lean differs from the paper's wording

These are deliberate; a reviewer should check each one against the paper.

1. **R1 has two forms.** The paper defines constructible as "isomorphic to an
   endpoint". `constructible_iff` is the fixed-name version (`Reachable N`,
   the empty-network state reached with the actual names as chosen); the
   paper's exact wording is `constructible_iso`, which adds the relabeling
   bijection. Both are proved.
2. **R2 is stated for fixed output names** as an equality of resulting
   networks (`op2.net (op1.net N) = op1.net (op2.net N)`), not merely up to
   isomorphism. This is the stronger "same endpoint" form asserted in the
   paragraph after the paper's Theorem 2. `D₁` is excluded on both instances,
   their outputs must be disjoint, and `op1 ≠ op2`; the alternatives are
   `Blocked N op1 op2` (and then both orders invalidate the other instance)
   or both orders are valid and equal.
3. **R3 is stated in host form with `Emb id X H`** (the inclusion embedding),
   and separately `r3_exists` gives the stage-based existence form. The paper
   states existence of a host of minimal length; `H.EL = X.EL` and
   `H.iota = X.iota` say exactly that R3 only adds difference edges. The
   minimal length itself is R4's `min_raw_length`.
4. **R4's `|X|₀` is defined as `sInf` over energies of reachable hosts**
   (`rawLen`), justified by `deriv_from_empty_length` (every derivation from
   the empty network to `N` has length exactly `energy N`). The paper's
   `min { len(π) : X ↪ N_π }` is this set because `Deriv` and `Reachable`
   have the same length (both proved: `reachable_deriv`, `Deriv.reachable`,
   `deriv_length_eq_energy`).
5. **`Infinite Name`** is the hypothesis on R3/R4/A.9: a countably infinite
   name supply is what the paper fixes in §1. Theorems about existing
   networks (R1, R2, `not_extensional`, `lower_bound`) do not need it.
6. **A.9 results**: 7(i), 7(ii), 8(i), 8(ii) are formalized; 7(iii)
   (directedness for D/L/R⁺-only extensions), 7(iv) (the counterexample with
   reuse), and 9–10 (dimensions/Buckingham π) are not:
   * 7(i) `extends_order`: `Extends` reflexive and transitive.
   * 7(ii) `exists_proper_extension`: every network has a proper extension.
   * 8(i) `extends_persist`: `Extends M N` gives `M.EL ⊆ N.EL`,
     `M.ED ⊆ N.ED`, `M.iota x ⊆ N.iota x`, and the endpoint maps agree on old
     edges: `M.endL e = N.endL e` for `e ∈ M.EL`, `M.endD e = N.endD e` for
     `e ∈ M.ED`.
   * 8(ii) `not_final_links`: for `x, y ∈ M.V` there is a proper extension `N`
     and a fresh `l ∉ M.EL` with `l ∈ N.EL` and `N.endL l = {x, y}`.
   The paper's 8(ii) wording "对 N 中任意两项 a、b，N 有一个延伸，其中 a 与 b
   之间的 L 的边多出一条" is exactly this statement about the endpoints.
7. **Appendix B**: formalized in terms of Mathlib's `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`
   (order types, pair constructions, `√2`, Dedekind cuts, non-orderability of
   `ℂ`).  The appendix's `step-count` table (B.6) and `B.7` interpretive
   remarks are not formalized as DLR statements; they are bookkeeping remarks
   about derivations, not mathematical theorems about the four number systems.
   The pair/order definitions are `Discrete`, `Complete`, `IntRel`, `RatRel`,
   `RatPairLt`, `DedekindCut`, `CutLe`, `cutUnion` in `Spec.lean`.
8. **The paper's counting conventions** (discounted blocks, logarithmic
   surcharge, successor-chain upper bound) are not formalized; `twoNet`
   exists as a concrete model of the successor chain and its energy is
   `3` by `decide`-level computation.
9. **`D(x)` and the parameter `x`.** In `Step.d N x hx a b d` the premise
   `x ∈ N.V` is required, but the resulting network `addD N a b d` does not
   depend on `x`: the new pair `{a, b}` and edge `d` are the same for every
   choice of existing term.  So `D(x)` and `D(y)` differ only in their names,
   and "where the distinction falls" is recorded in the formalization only by
   the fresh names, not by `x`.  This matches the paper's definition (p. 2:
   "The input `x` is not an endpoint of the new edge"); the book's 3.2 phrase
   "落在哪里由人决定" should be read with this caveat.

## What the definitions are (reading guide for `Spec.lean`)

* `Net`: `V` terms, `ED` difference edges, `EL` link edges (`Finset`), `endD`
  `Finset` endpoints, `endL` `Multiset` endpoints, `iota : Name → Finset Sub`.
* `WF`: the three name sets are disjoint; every difference edge has two
  endpoints in `V`, every link edge is a 2-multiset of endpoints in `V`;
  every internal is a subnetwork (`IsSub`); `iota` is empty off `V`; `endD`
  empty / `endL` zero off the edge sets.
* `mem N y x` := `y` occurs in some internal of `x`; `Reach` := reflexive
  transitive closure; `Reach1` := transitive closure; `cl N S t` := `t` reaches
  some term of `S`.
* `Matching`, `InternalsHaveEdges`, `Acyclic` are the three conditions (a)–(c)
  verbatim.
* `Step` is the five-rule induction (`d1`, `d`, `link`, `rNew`, `rReuse`);
  `Reachable N` := `ReflTransGen Step (emptyNet) N`.
* `energy N = |ED| + |EL| + Σ_{x∈V} |iota x|`; `Deriv Name M N k` := a legal
  `k`-step derivation.
* `Emb f X N` := injective `f`, preserving edge kinds, endpoints and internals
  (`mapSub`).
* `Stage X` := `WF X`, difference-edge endpoints have empty interna, distinct
  difference edges are disjoint on endpoints, `InternalsHaveEdges X`,
  `Acyclic X`; `zeroIota`, `ends`, `unmatched = zeroIota \ ends`;
  `extraEdges X = ceilHalf |unmatched X|`; `ceilHalf n = n/2 + n%2`.
* `Op` with `Op.Valid`, `Op.net`, `Op.outputs`; `Blocked N op1 op2`;
  `notD1 op`; `relabel e N` along `e : Name ≃ Name`; `Extends N N'` :=
  `ReflTransGen Step N N'`.
* Appendix B: `Discrete α` (every element with a successor has an immediate
  one); `Complete α` (every nonempty bounded-above subset has a least upper
  bound); `IntRel p q := p.1 + q.2 = q.1 + p.2`; `RatRel p q := p.1 * q.2 = q.1 * p.2`;
  `RatPairLt p q := p.1 * q.2 < q.1 * p.2`; `DedekindCut` (nonempty proper lower
  set of `ℚ` with no maximum, `lt_of_mem` stating `a < b` for `a ∈ A`, `b ∉ A`);
  `CutLe x y := x.A ⊆ y.A`; `cutUnion s := {q | ∃ c ∈ s, q ∈ c.A}`.
