import Spec

/-! ===== from Steps.lean ===== -/

/-!
# DLR — operations and one-step relation

Five rules: `D₁`, `D(x)`, `L(a,b)`, `R⁺(S)`, `R⁰(S,t)`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! The definitions `addD`, `addL`, `addRnew`, `addRreuse`, `Fresh` and the
inductive relation `Step` are in `Spec.lean`. -/

end DLR

/-! ===== from WFSteps.lean ===== -/

/-!
# Well-formedness is preserved by every step
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma emptyNet_WF (Name : Type) [DecidableEq Name] : WF (emptyNet Name) where
  disj_V_ED := by simp [emptyNet]
  disj_V_EL := by simp [emptyNet]
  disj_ED_EL := by simp [emptyNet]
  endD_card := by intro e he; simp [emptyNet] at he
  endD_sub := by intro e he; simp [emptyNet] at he
  endL_card := by intro e he; simp [emptyNet] at he
  endL_sub := by intro e he; simp [emptyNet] at he
  isSub := by intro x hx; simp [emptyNet] at hx
  iota_empty := by intro x hx; rfl
  endD_empty := by intro e he; rfl
  endL_zero := by intro e he; rfl

/-! ### Helpers for the four constructors -/

@[simp] lemma addD_V (N : Net Name) (a b d : Name) :
    (addD N a b d).V = insert a (insert b N.V) := rfl
@[simp] lemma addD_ED (N : Net Name) (a b d : Name) :
    (addD N a b d).ED = insert d N.ED := rfl
@[simp] lemma addD_EL (N : Net Name) (a b d : Name) :
    (addD N a b d).EL = N.EL := rfl
@[simp] lemma addD_endD (N : Net Name) (a b d : Name) :
    (addD N a b d).endD = Function.update N.endD d {a, b} := rfl
@[simp] lemma addD_endL (N : Net Name) (a b d : Name) :
    (addD N a b d).endL = N.endL := rfl
@[simp] lemma addD_iota (N : Net Name) (a b d : Name) :
    (addD N a b d).iota = Function.update (Function.update N.iota a ∅) b ∅ := rfl

@[simp] lemma addL_V (N : Net Name) (a b l : Name) : (addL N a b l).V = N.V := rfl
@[simp] lemma addL_ED (N : Net Name) (a b l : Name) : (addL N a b l).ED = N.ED := rfl
@[simp] lemma addL_EL (N : Net Name) (a b l : Name) :
    (addL N a b l).EL = insert l N.EL := rfl
@[simp] lemma addL_endD (N : Net Name) (a b l : Name) :
    (addL N a b l).endD = N.endD := rfl
@[simp] lemma addL_endL (N : Net Name) (a b l : Name) :
    (addL N a b l).endL = Function.update N.endL l ({a, b} : Multiset Name) := rfl
@[simp] lemma addL_iota (N : Net Name) (a b l : Name) : (addL N a b l).iota = N.iota := rfl

@[simp] lemma addRnew_V (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).V = insert t N.V := rfl
@[simp] lemma addRnew_ED (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).ED = N.ED := rfl
@[simp] lemma addRnew_EL (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).EL = N.EL := rfl
@[simp] lemma addRnew_endD (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).endD = N.endD := rfl
@[simp] lemma addRnew_endL (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).endL = N.endL := rfl
@[simp] lemma addRnew_iota (N : Net Name) (S : Sub Name) (t : Name) :
    (addRnew N S t).iota = Function.update N.iota t {S} := rfl

@[simp] lemma addRreuse_V (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).V = N.V := rfl
@[simp] lemma addRreuse_ED (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).ED = N.ED := rfl
@[simp] lemma addRreuse_EL (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).EL = N.EL := rfl
@[simp] lemma addRreuse_endD (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).endD = N.endD := rfl
@[simp] lemma addRreuse_endL (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).endL = N.endL := rfl
@[simp] lemma addRreuse_iota (N : Net Name) (S : Sub Name) (t : Name) :
    (addRreuse N S t).iota = Function.update N.iota t (insert S (N.iota t)) := rfl

/-! ### `addD` -/

lemma WF_addD {N : Net Name} (h : WF N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : WF (addD N a b d) where
  disj_V_ED := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addD_V, addD_ED, Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx
    · rcases hy with rfl | hy
      · exact hda rfl
      · exact ha.2.1 hy
    · rcases hy with rfl | hy
      · exact hdb rfl
      · exact hb.2.1 hy
    · rcases hy with rfl | hy
      · exact hd.1 hx
      · exact (Finset.disjoint_left.mp h.disj_V_ED hx hy)
  disj_V_EL := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addD_V, addD_EL, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact ha.2.2 hy
    · exact hb.2.2 hy
    · exact (Finset.disjoint_left.mp h.disj_V_EL hx hy)
  disj_ED_EL := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addD_ED, addD_EL, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hd.2.2 hy
    · exact (Finset.disjoint_left.mp h.disj_ED_EL hx hy)
  endD_card := by
    intro e he
    simp only [addD_ED, Finset.mem_insert] at he
    rcases he with rfl | he
    · simp only [addD_endD, Function.update_self]; exact Finset.card_pair hab
    · have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ he)
      simp only [addD_endD, Function.update_of_ne hne]
      exact h.endD_card e he
  endD_sub := by
    intro e he
    simp only [addD_ED, Finset.mem_insert] at he
    rcases he with rfl | he
    · simp only [addD_endD, Function.update_self, addD_V]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ he)
      simp only [addD_endD, Function.update_of_ne hne, addD_V]
      intro x hx
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h.endD_sub e he hx))
  endL_card := by
    intro e he
    exact h.endL_card e he
  endL_sub := by
    intro e he x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h.endL_sub e he x hx))
  isSub := by
    intro x hx S hS
    simp only [addD_V, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · simp only [addD_iota, Function.update_of_ne hab, Function.update_self] at hS
      exact (Finset.notMem_empty _ hS).elim
    · simp only [addD_iota, Function.update_self] at hS
      exact (Finset.notMem_empty _ hS).elim
    · have hxa : x ≠ a := fun h' => ha.1 (h' ▸ hx)
      have hxb : x ≠ b := fun h' => hb.1 (h' ▸ hx)
      simp only [addD_iota, Function.update_of_ne hxb, Function.update_of_ne hxa] at hS
      have h0 := h.isSub x hx S hS
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h0.1 hy))
      · intro e he
        rcases Finset.mem_union.mp (h0.2.1 he) with hD | hL
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hD)
        · exact Finset.mem_union_right _ hL
      · intro e he hD
        rcases Finset.mem_union.mp (h0.2.1 he) with hD' | hL'
        · have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ hD')
          simp only [addD_endD, Function.update_of_ne hne]
          exact h0.2.2.1 e he hD'
        · -- e ∈ N.EL, so e cannot be in (addD).ED
          rw [addD_ED] at hD
          simp only [Finset.mem_insert] at hD
          rcases hD with rfl | hD
          · exact (hd.2.2 hL').elim
          · exact (Finset.disjoint_left.mp h.disj_ED_EL hD hL').elim
      · intro e he hL x' hx'
        exact h0.2.2.2 e he hL x' hx'
  iota_empty := by
    intro x hx
    simp only [addD_V, Finset.mem_insert, not_or] at hx
    rcases hx with ⟨hxa, hxb, hxV⟩
    simp only [addD_iota]
    rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
    exact h.iota_empty x hxV
  endD_empty := by
    intro e he
    simp only [addD_ED, Finset.mem_insert, not_or] at he
    rcases he with ⟨hed, heD⟩
    simp only [addD_endD]
    rw [Function.update_of_ne hed]
    exact h.endD_empty e heD
  endL_zero := by
    intro e he; exact h.endL_zero e he

/-! ### `addL` -/

lemma WF_addL {N : Net Name} (h : WF N) {a b l : Name}
    (ha : a ∈ N.V) (hb : b ∈ N.V) (hl : Fresh N l) : WF (addL N a b l) where
  disj_V_ED := by simpa using h.disj_V_ED
  disj_V_EL := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addL_EL, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hl.1 hx
    · exact (Finset.disjoint_left.mp h.disj_V_EL hx hy)
  disj_ED_EL := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addL_EL, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact hl.2.1 hx
    · exact (Finset.disjoint_left.mp h.disj_ED_EL hx hy)
  endD_card := by intro e he; exact h.endD_card e he
  endD_sub := by intro e he; exact h.endD_sub e he
  endL_card := by
    intro e he
    simp only [addL_EL, Finset.mem_insert] at he
    rcases he with rfl | he
    · simp only [addL_endL, Function.update_self]
      exact Multiset.card_pair a b
    · have hne : e ≠ l := fun h' => hl.2.2 (h' ▸ he)
      simp only [addL_endL, Function.update_of_ne hne]
      exact h.endL_card e he
  endL_sub := by
    intro e he x hx
    simp only [addL_EL, Finset.mem_insert] at he
    rcases he with rfl | he
    · simp only [addL_endL, Function.update_self] at hx
      simp [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · have hne : e ≠ l := fun h' => hl.2.2 (h' ▸ he)
      simp only [addL_endL, Function.update_of_ne hne] at hx
      exact h.endL_sub e he x hx
  isSub := by
    intro x hx S hS
    have h0 := h.isSub x hx S hS
    refine ⟨h0.1, ?_, ?_, ?_⟩
    · -- edges subset
      intro e he
      rcases Finset.mem_union.mp (h0.2.1 he) with hD | hL
      · exact Finset.mem_union_left _ hD
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hL)
    · -- difference-edge endpoints
      intro e he hD
      exact h0.2.2.1 e he hD
    · -- link-edge endpoints
      intro e he hL x' hx'
      rw [addL_EL] at hL
      simp only [Finset.mem_insert] at hL
      rcases hL with rfl | hLEN
      · -- e = l is impossible: S.edges ⊆ N.ED ∪ N.EL and l is fresh
        rcases Finset.mem_union.mp (h0.2.1 he) with hED | hEL
        · exact (hl.2.1 hED).elim
        · exact (hl.2.2 hEL).elim
      · have hne : e ≠ l := fun h' => hl.2.2 (h' ▸ hLEN)
        simp only [addL_endL, Function.update_of_ne hne] at hx'
        exact h0.2.2.2 e he hLEN x' hx'
  iota_empty := by intro x hx; exact h.iota_empty x hx
  endD_empty := by intro e he; exact h.endD_empty e he
  endL_zero := by
    intro e he
    simp only [addL_EL, Finset.mem_insert, not_or] at he
    rcases he with ⟨hel, heL⟩
    simp only [addL_endL]
    rw [Function.update_of_ne hel]
    exact h.endL_zero e heL

/-! ### `addRnew` -/

lemma WF_addRnew {N : Net Name} (h : WF N) {S : Sub Name} {t : Name}
    (hS : IsSub N S) (ht : Fresh N t) : WF (addRnew N S t) where
  disj_V_ED := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addRnew_V, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ht.2.1 hy
    · exact (Finset.disjoint_left.mp h.disj_V_ED hx hy)
  disj_V_EL := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [addRnew_V, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ht.2.2 hy
    · exact (Finset.disjoint_left.mp h.disj_V_EL hx hy)
  disj_ED_EL := by simpa using h.disj_ED_EL
  endD_card := by intro e he; exact h.endD_card e he
  endD_sub := by
    intro e he x hx
    exact Finset.mem_insert_of_mem (h.endD_sub e he hx)
  endL_card := by intro e he; exact h.endL_card e he
  endL_sub := by
    intro e he x hx
    exact Finset.mem_insert_of_mem (h.endL_sub e he x hx)
  isSub := by
    intro x hx S' hS'
    simp only [addRnew_V, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp only [addRnew_iota, Function.update_self] at hS'
      have hS'' : S' = S := by simpa using hS'
      rw [hS'']
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy; exact Finset.mem_insert_of_mem (hS.1 hy)
      · intro e he
        rcases Finset.mem_union.mp (hS.2.1 he) with hD | hL
        · exact Finset.mem_union_left _ hD
        · exact Finset.mem_union_right _ hL
      · intro e he hD; exact hS.2.2.1 e he hD
      · intro e he hL x' hx'; exact hS.2.2.2 e he hL x' hx'
    · have hxt : x ≠ t := fun h' => ht.1 (h' ▸ hx)
      simp only [addRnew_iota, Function.update_of_ne hxt] at hS'
      have h0 := h.isSub x hx S' hS'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy; exact Finset.mem_insert_of_mem (h0.1 hy)
      · intro e he
        rcases Finset.mem_union.mp (h0.2.1 he) with hD | hL
        · exact Finset.mem_union_left _ hD
        · exact Finset.mem_union_right _ hL
      · intro e he hD; exact h0.2.2.1 e he hD
      · intro e he hL x' hx'; exact h0.2.2.2 e he hL x' hx'
  iota_empty := by
    intro x hx
    simp only [addRnew_V, Finset.mem_insert, not_or] at hx
    rcases hx with ⟨hxt, hxV⟩
    simp only [addRnew_iota]
    rw [Function.update_of_ne hxt]
    exact h.iota_empty x hxV
  endD_empty := by intro e he; exact h.endD_empty e he
  endL_zero := by intro e he; exact h.endL_zero e he

/-! ### `addRreuse` -/

lemma WF_addRreuse {N : Net Name} (h : WF N) {S : Sub Name} {t : Name}
    (hS : IsSub N S) (htV : t ∈ N.V) : WF (addRreuse N S t) where
  disj_V_ED := by simpa using h.disj_V_ED
  disj_V_EL := by simpa using h.disj_V_EL
  disj_ED_EL := by simpa using h.disj_ED_EL
  endD_card := by intro e he; exact h.endD_card e he
  endD_sub := by intro e he; exact h.endD_sub e he
  endL_card := by intro e he; exact h.endL_card e he
  endL_sub := by intro e he; exact h.endL_sub e he
  isSub := by
    intro x hx S' hS'
    simp only [addRreuse_iota] at hS'
    by_cases hxt : x = t
    · subst hxt
      simp only [Function.update_self, Finset.mem_insert] at hS'
      rcases hS' with rfl | hS'
      · exact hS
      · exact h.isSub x hx S' hS'
    · simp only [Function.update_of_ne hxt] at hS'
      exact h.isSub x hx S' hS'
  iota_empty := by
    intro x hx
    simp only [addRreuse_iota]
    have hxt : x ≠ t := fun h' => hx (h' ▸ htV)
    simp only [Function.update_of_ne hxt]
    exact h.iota_empty x hx
  endD_empty := by intro e he; exact h.endD_empty e he
  endL_zero := by intro e he; exact h.endL_zero e he

/-- **Every legal step preserves well-formedness.** -/
theorem WF_step {N N' : Net Name} (h : WF N) (hs : Step N N') : WF N' := by
  cases hs with
  | d1 hV a b d ha hb hd hab hda hdb =>
      exact WF_addD h ha hb hd hab hda hdb
  | d x hx a b d ha hb hd hab hda hdb =>
      exact WF_addD h ha hb hd hab hda hdb
  | link a b ha hb l hl =>
      exact WF_addL h ha hb hl
  | rNew S t hS hne ht =>
      exact WF_addRnew h hS ht
  | rReuse S t hS hne tV tne hnotin hcl =>
      exact WF_addRreuse h hS tV

/-! ### The first distinction is well-formed and not extensional -/

/-- The two-term network produced by `D₁` (`0, 1`, edge `2`) is well-formed. -/
theorem d1Net_WF : WF (Name := Nat) d1Net where
  disj_V_ED := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [d1Net, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> simp at hx'
  disj_V_EL := by simp [d1Net]
  disj_ED_EL := by simp [d1Net]
  endD_card := by
    intro e he
    simp only [d1Net, Finset.mem_singleton] at he
    subst he
    simp [d1Net]
  endD_sub := by
    intro e he
    simp only [d1Net, Finset.mem_singleton] at he
    subst he
    intro x hx
    simp only [d1Net] at hx ⊢
    simpa using hx
  endL_card := by
    intro e he; simp [d1Net] at he
  endL_sub := by
    intro e he; simp [d1Net] at he
  isSub := by
    intro x hx S hS; simp [d1Net] at hS
  iota_empty := by
    intro x hx; rfl
  endD_empty := by
    intro e he
    simp only [d1Net, Finset.mem_singleton] at he
    simp [d1Net, he]
  endL_zero := by
    intro e he; rfl

/-- **Non-extensionality**: `d1Net` is well-formed and its two terms are
distinct, have the same members (none), and are not identified. -/
theorem not_extensional :
    ∃ N : Net Nat, WF N ∧ ∃ x y, x ∈ N.V ∧ y ∈ N.V ∧ x ≠ y ∧
      (∀ z, mem N z x ↔ mem N z y) := by
  refine ⟨d1Net, d1Net_WF, 0, 1, ?_, ?_, ?_, ?_⟩
  · simp [d1Net]
  · simp [d1Net]
  · decide
  · intro z
    simp [mem, d1Net]
end DLR

/-! ===== from Invariants.lean ===== -/

/-!
# Invariants preserved by every step

R1 necessity: every constructible network satisfies (a) `Matching`,
(b) `InternalsHaveEdges`, (c) `Acyclic`.  This file proves preservation of
(a) and (b); `Acyclic` is in `Reach.lean`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Degree helpers -/

lemma mem_endD_of_mem_ED {N : Net Name} (h : WF N) {e : Name} (he : e ∈ N.ED) {x : Name}
    (hx : x ∈ N.endD e) : x ∈ N.V := h.endD_sub e he hx

lemma notMem_endD_of_notMem_V {N : Net Name} (h : WF N) {e x : Name} (hx : x ∉ N.V) :
    x ∉ N.endD e := by
  intro hxe
  by_cases he : e ∈ N.ED
  · exact hx (h.endD_sub e he hxe)
  · have h0 := h.endD_empty e he
    rw [h0] at hxe
    exact Finset.notMem_empty x hxe

lemma diffDegree_eq_zero_of_notMem_V {N : Net Name} (h : WF N) {x : Name} (hx : x ∉ N.V) :
    diffDegree N x = 0 := by
  unfold diffDegree
  have hf : N.ED.filter (fun e => decide (x ∈ N.endD e)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    have : ¬ x ∈ N.endD e := notMem_endD_of_notMem_V h hx
    simpa using this
  rw [hf]
  rfl

lemma diffDegree_addD_old {N : Net Name} (h : WF N) {a b d x : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
    (hx : x ∈ N.V) : diffDegree (addD N a b d) x = diffDegree N x := by
  unfold diffDegree
  have hxa : x ≠ a := fun h' => ha.1 (h' ▸ hx)
  have hxb : x ≠ b := fun h' => hb.1 (h' ▸ hx)
  have hxd : x ≠ d := fun h' => hd.1 (h' ▸ hx)
  have hnot : ¬ x ∈ (addD N a b d).endD d := by
    simp only [addD_endD, Function.update_self]
    intro hxmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h' | h'
    · exact hxa h'
    · exact hxb h'
  have hfilter : (addD N a b d).ED.filter (fun e => decide (x ∈ (addD N a b d).endD e))
      = N.ED.filter (fun e => decide (x ∈ N.endD e)) := by
    simp only [addD_ED]
    rw [Finset.filter_insert]
    have hnot' : ¬ x ∈ (addD N a b d).endD d := hnot
    simp only [hnot', decide_false]
    -- the filters agree on N.ED since endD same off d
    congr 1
    apply Finset.filter_congr
    intro e he
    have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ he)
    simp only [addD_endD, Function.update_of_ne hne]
  rw [hfilter]

lemma diffDegree_addD_new {N : Net Name} (h : WF N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    diffDegree (addD N a b d) a = 1 ∧ diffDegree (addD N a b d) b = 1 := by
  have hnota : ∀ e ∈ N.ED, a ∉ N.endD e := fun e he hxe => ha.1 (h.endD_sub e he hxe)
  have hnotb : ∀ e ∈ N.ED, b ∉ N.endD e := fun e he hxe => hb.1 (h.endD_sub e he hxe)
  have hfilt_a : (addD N a b d).ED.filter (fun e => decide (a ∈ (addD N a b d).endD e))
      = {d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, addD_ED, addD_endD, Finset.mem_insert]
    constructor
    · rintro ⟨he, hmem⟩
      have hmem' : a ∈ Function.update N.endD d {a, b} e := of_decide_eq_true hmem
      rcases he with rfl | he
      · rfl
      · have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ he)
        rw [Function.update_of_ne hne] at hmem'
        exact (hnota e he hmem').elim
    · intro he
      subst he
      refine ⟨Or.inl rfl, ?_⟩
      simp only [Function.update_self]
      exact decide_eq_true (Finset.mem_insert_self a _)
  have hfilt_b : (addD N a b d).ED.filter (fun e => decide (b ∈ (addD N a b d).endD e))
      = {d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, addD_ED, addD_endD, Finset.mem_insert]
    constructor
    · rintro ⟨he, hmem⟩
      have hmem' : b ∈ Function.update N.endD d {a, b} e := of_decide_eq_true hmem
      rcases he with rfl | he
      · rfl
      · have hne : e ≠ d := fun h' => hd.2.1 (h' ▸ he)
        rw [Function.update_of_ne hne] at hmem'
        exact (hnotb e he hmem').elim
    · intro he
      subst he
      refine ⟨Or.inl rfl, ?_⟩
      simp only [Function.update_self]
      exact decide_eq_true (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  constructor
  · unfold diffDegree; rw [hfilt_a]; rfl
  · unfold diffDegree; rw [hfilt_b]; rfl

lemma diffDegree_addL {N : Net Name} {a b l x : Name} :
    diffDegree (addL N a b l) x = diffDegree N x := rfl

lemma diffDegree_addRnew {N : Net Name} {S : DLR.Sub Name} {t x : Name} :
    diffDegree (addRnew N S t) x = diffDegree N x := rfl

lemma diffDegree_addRreuse {N : Net Name} {S : DLR.Sub Name} {t x : Name} :
    diffDegree (addRreuse N S t) x = diffDegree N x := rfl

/-! ### (a) Matching is preserved -/

lemma matching_addD {N : Net Name} (h : WF N) (hm : Matching N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) : Matching (addD N a b d) := by
  intro x hx
  simp only [addD_V, Finset.mem_insert] at hx
  rcases hx with rfl | rfl | hx
  · -- x = a
    left
    constructor
    · simp only [addD_iota, Function.update_of_ne hab, Function.update_self]
    · exact (diffDegree_addD_new h ha hb hd hab hda hdb).1
  · -- x = b
    left
    constructor
    · simp only [addD_iota, Function.update_self]
    · exact (diffDegree_addD_new h ha hb hd hab hda hdb).2
  · -- x ∈ N.V
    have hxa : x ≠ a := fun h' => ha.1 (h' ▸ hx)
    have hxb : x ≠ b := fun h' => hb.1 (h' ▸ hx)
    rw [diffDegree_addD_old h ha hb hd hx]
    have hix : (addD N a b d).iota x = N.iota x := by
      simp only [addD_iota, Function.update_of_ne hxb, Function.update_of_ne hxa]
    rw [hix]
    exact hm x hx

lemma matching_addL {N : Net Name} (hm : Matching N) {a b l : Name} :
    Matching (addL N a b l) := by
  intro x hx
  have hV : (addL N a b l).V = N.V := rfl
  rw [hV] at hx
  have h := hm x hx
  have hix : (addL N a b l).iota x = N.iota x := rfl
  have hdd : diffDegree (addL N a b l) x = diffDegree N x := diffDegree_addL
  rw [hix, hdd]
  exact h

lemma matching_addRnew {N : Net Name} (h : WF N) (hm : Matching N) {S : Sub Name}
    {t : Name} (ht : Fresh N t) : Matching (addRnew N S t) := by
  intro x hx
  simp only [addRnew_V, Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · -- x = t: fresh, so degree 0 and iota nonempty
    right
    constructor
    · simp only [addRnew_iota, Function.update_self]
      simp
    · rw [diffDegree_addRnew]
      exact diffDegree_eq_zero_of_notMem_V h ht.1
  · have hxt : x ≠ t := fun h' => ht.1 (h' ▸ hx)
    rw [diffDegree_addRnew]
    have hix : (addRnew N S t).iota x = N.iota x := by
      simp only [addRnew_iota, Function.update_of_ne hxt]
    rw [hix]
    exact hm x hx

lemma matching_addRreuse {N : Net Name} (hm : Matching N) {S : Sub Name}
    {t : Name} (htV : t ∈ N.V) (hne : N.iota t ≠ ∅) : Matching (addRreuse N S t) := by
  intro x hx
  have hV : (addRreuse N S t).V = N.V := rfl
  rw [hV] at hx
  rw [diffDegree_addRreuse]
  have h := hm x hx
  by_cases hxt : x = t
  · subst hxt
    -- iota t becomes insert S (iota t), still nonempty
    right
    constructor
    · simp only [addRreuse_iota, Function.update_self]
      simp
    · rcases h with h1 | h2
      · exact absurd h1.1 hne
      · exact h2.2
  · have hix : (addRreuse N S t).iota x = N.iota x := by
      simp only [addRreuse_iota, Function.update_of_ne hxt]
    rw [hix]
    exact h

/-! ### (b) InternalsHaveEdges is preserved -/

lemma ihe_addD {N : Net Name} (hi : InternalsHaveEdges N) {a b d : Name}
    (hab : a ≠ b) : InternalsHaveEdges (addD N a b d) := by
  intro x S hS
  simp only [addD_iota, Finset.mem_insert] at hS
  by_cases hxa : x = a
  · subst hxa
    simp only [Function.update_of_ne hab, Function.update_self, Finset.notMem_empty] at hS
  · by_cases hxb : x = b
    · subst hxb
      simp only [Function.update_self, Finset.notMem_empty] at hS
    · simp only [Function.update_of_ne hxb, Function.update_of_ne hxa] at hS
      exact hi x S hS

lemma ihe_addL {N : Net Name} (hi : InternalsHaveEdges N) {a b l : Name} :
    InternalsHaveEdges (addL N a b l) := by
  intro x S hS
  exact hi x S hS

lemma ihe_addRnew {N : Net Name} (hi : InternalsHaveEdges N) {S : DLR.Sub Name}
    {t : Name} (hS : IsSub N S) (hne : S.edges.Nonempty) : InternalsHaveEdges (addRnew N S t) := by
  intro x S' hS'
  simp only [addRnew_iota, Finset.mem_insert] at hS'
  by_cases hxt : x = t
  · subst hxt
    rw [Function.update_self] at hS'
    simp only [Finset.mem_singleton] at hS'
    rw [hS']
    exact hne
  · rw [Function.update_of_ne hxt] at hS'
    exact hi x S' hS'

lemma ihe_addRreuse {N : Net Name} (hi : InternalsHaveEdges N) {S : DLR.Sub Name}
    {t : Name} (hS : IsSub N S) (hne : S.edges.Nonempty) : InternalsHaveEdges (addRreuse N S t) := by
  intro x S' hS'
  simp only [addRreuse_iota, Finset.mem_insert] at hS'
  by_cases hxt : x = t
  · subst hxt
    rw [Function.update_self] at hS'
    simp only [Finset.mem_insert] at hS'
    rcases hS' with rfl | hS'
    · exact hne
    · exact hi x S' hS'
  · rw [Function.update_of_ne hxt] at hS'
    exact hi x S' hS'


/-- **R1 necessity, conditions (a) and (b):** preserved by every step. -/
theorem matching_preserved {N N' : Net Name} (h : WF N) (hm : Matching N)
    (hs : Step N N') : Matching N' := by
  induction hs with
  | d1 hV a b d ha hb hd hab hda hdb =>
      exact matching_addD h hm ha hb hd hab hda hdb
  | d x hx a b d ha hb hd hab hda hdb =>
      exact matching_addD h hm ha hb hd hab hda hdb
  | link a b ha hb l hl =>
      exact matching_addL hm
  | rNew S t hS hne ht =>
      exact matching_addRnew h hm ht
  | rReuse S t hS hne tV tne hnotin hcl =>
      exact matching_addRreuse hm tV tne

theorem ihe_preserved {N N' : Net Name} (hi : InternalsHaveEdges N)
    (hs : Step N N') : InternalsHaveEdges N' := by
  induction hs with
  | d1 hV a b d ha hb hd hab hda hdb =>
      exact ihe_addD hi hab
  | d x hx a b d ha hb hd hab hda hdb =>
      exact ihe_addD hi hab
  | link a b ha hb l hl =>
      exact ihe_addL hi
  | rNew S t hS hne ht =>
      exact ihe_addRnew hi hS hne
  | rReuse S t hS hne tV tne hnotin hcl =>
      exact ihe_addRreuse hi hS hne

end DLR

/-! ===== from Reach.lean ===== -/

/-!
# Membership reachability and acyclicity

Acyclicity of `◁` is preserved by every step, completing the necessity
direction of R1 (conditions (a), (b), (c)).
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### How `mem` changes under one step -/

lemma mem_addD_iff {N : Net Name} {a b d : Name} (h : WF N)
    (ha : Fresh N a) (hb : Fresh N b) (hab : a ≠ b) (x y : Name) :
    mem (addD N a b d) x y ↔ mem N x y := by
  unfold mem
  constructor
  · rintro ⟨S, hS, hx⟩
    have hS' : S ∈ Function.update (Function.update N.iota a ∅) b ∅ y := hS
    by_cases hya : y = a
    · subst hya
      rw [Function.update_of_ne hab, Function.update_self] at hS'
      exact (Finset.notMem_empty _ hS').elim
    · by_cases hyb : y = b
      · subst hyb
        rw [Function.update_self] at hS'
        exact (Finset.notMem_empty _ hS').elim
      · simp only [Function.update_of_ne hyb, Function.update_of_ne hya] at hS'
        exact ⟨S, hS', hx⟩
  · rintro ⟨S, hS, hx⟩
    refine ⟨S, ?_, hx⟩
    show S ∈ Function.update (Function.update N.iota a ∅) b ∅ y
    by_cases hya : y = a
    · subst hya
      have h0 := h.iota_empty y (show y ∉ N.V from ha.1)
      rw [h0] at hS
      exact (Finset.notMem_empty _ hS).elim
    · by_cases hyb : y = b
      · subst hyb
        have h0 := h.iota_empty y (show y ∉ N.V from hb.1)
        rw [h0] at hS
        exact (Finset.notMem_empty _ hS).elim
      · simp only [Function.update_of_ne hyb, Function.update_of_ne hya]
        exact hS

lemma mem_addL_iff {N : Net Name} {a b l : Name} (x y : Name) :
    mem (addL N a b l) x y ↔ mem N x y := Iff.rfl

lemma mem_addRnew_old {N : Net Name} {S : DLR.Sub Name} {t : Name} (x y : Name)
    (hyt : y ≠ t) : mem (addRnew N S t) x y ↔ mem N x y := by
  unfold mem
  constructor
  · rintro ⟨S', hS', hx⟩
    have hS'' : S' ∈ Function.update N.iota t {S} y := hS'
    rw [Function.update_of_ne hyt] at hS''
    exact ⟨S', hS'', hx⟩
  · rintro ⟨S', hS', hx⟩
    refine ⟨S', ?_, hx⟩
    show S' ∈ Function.update N.iota t {S} y
    rw [Function.update_of_ne hyt]
    exact hS'

lemma mem_addRnew_self {N : Net Name} (h : WF N) {S : DLR.Sub Name} {t : Name}
    (ht : Fresh N t) (x : Name) :
    mem (addRnew N S t) x t ↔ mem N x t ∨ x ∈ S.terms := by
  unfold mem
  constructor
  · rintro ⟨S', hS', hx⟩
    have hS'' : S' ∈ Function.update N.iota t {S} t := hS'
    rw [Function.update_self] at hS''
    have hEq : S' = S := by simpa using hS''
    rw [hEq] at hx
    exact Or.inr hx
  · rintro (⟨S', hS', hx⟩ | hx)
    · have h0 := h.iota_empty t ht.1
      rw [h0] at hS'
      exact (Finset.notMem_empty _ hS').elim
    · exact ⟨S, by simp [Function.update_self], hx⟩

lemma mem_addRreuse_old {N : Net Name} {S : DLR.Sub Name} {t : Name} (x y : Name)
    (hyt : y ≠ t) : mem (addRreuse N S t) x y ↔ mem N x y := by
  unfold mem
  constructor
  · rintro ⟨S', hS', hx⟩
    have hS'' : S' ∈ Function.update N.iota t (insert S (N.iota t)) y := hS'
    rw [Function.update_of_ne hyt] at hS''
    exact ⟨S', hS'', hx⟩
  · rintro ⟨S', hS', hx⟩
    refine ⟨S', ?_, hx⟩
    show S' ∈ Function.update N.iota t (insert S (N.iota t)) y
    rw [Function.update_of_ne hyt]
    exact hS'

lemma mem_addRreuse_self {N : Net Name} {S : DLR.Sub Name} {t : Name} (x : Name) :
    mem (addRreuse N S t) x t ↔ mem N x t ∨ x ∈ S.terms := by
  unfold mem
  constructor
  · rintro ⟨S', hS', hx⟩
    have hS'' : S' ∈ Function.update N.iota t (insert S (N.iota t)) t := hS'
    rw [Function.update_self] at hS''
    simp only [Finset.mem_insert] at hS''
    rcases hS'' with hEq | hS'
    · rw [hEq] at hx
      exact Or.inr hx
    · exact Or.inl ⟨S', hS', hx⟩
  · rintro (⟨S', hS', hx⟩ | hx)
    · refine ⟨S', ?_, hx⟩
      show S' ∈ Function.update N.iota t (insert S (N.iota t)) t
      rw [Function.update_self]
      exact Finset.mem_insert_of_mem hS'
    · refine ⟨S, ?_, hx⟩
      show S ∈ Function.update N.iota t (insert S (N.iota t)) t
      rw [Function.update_self]
      exact Finset.mem_insert_self S _

end DLR

/-! ===== from Acyclic.lean ===== -/

/-!
# Acyclicity is preserved by every step

For `D`/`L` membership does not change; for `R⁺`/`R⁰` the only new members
are `x ◁ t` with `x ∈ V_S` (and `t` fresh or subject to `t ∉ cl(S)`), which
cannot close a cycle.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma reach_of_mem_iff {M N : Net Name} (hm : ∀ x y, mem M x y ↔ mem N x y)
    {x y : Name} : Reach M x y ↔ Reach N x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ((hm _ _).1 hbc)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ((hm _ _).2 hbc)

lemma reach1_of_mem_iff {M N : Net Name} (hm : ∀ x y, mem M x y ↔ mem N x y)
    {x y : Name} : Reach1 M x y ↔ Reach1 N x y := by
  constructor
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single hab => exact Relation.TransGen.single ((hm _ _).1 hab)
    | head hab _ ih => exact Relation.TransGen.head ((hm _ _).1 hab) ih
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single hab => exact Relation.TransGen.single ((hm _ _).2 hab)
    | head hab _ ih => exact Relation.TransGen.head ((hm _ _).2 hab) ih

lemma acyclic_addD {N : Net Name} (h : WF N) (ha : Acyclic N) {a b d : Name}
    (hfa : Fresh N a) (hfb : Fresh N b) (hab : a ≠ b) : Acyclic (addD N a b d) := by
  intro x hx
  exact ha x ((reach1_of_mem_iff (mem_addD_iff h hfa hfb hab)).1 hx)

lemma acyclic_addL {N : Net Name} (ha : Acyclic N) {a b l : Name} :
    Acyclic (addL N a b l) := by
  intro x hx
  exact ha x ((reach1_of_mem_iff (mem_addL_iff (a := a) (b := b) (l := l))).1 hx)

/-! ### The shape of new membership in `R⁺` and `R⁰` -/

lemma mem_addRnew_iff_val {N : Net Name} (h : WF N) {S : DLR.Sub Name} {t : Name}
    (ht : Fresh N t) (x y : Name) :
    mem (addRnew N S t) x y ↔ mem N x y ∨ (y = t ∧ x ∈ S.terms) := by
  by_cases hyt : y = t
  · subst hyt
    simpa using mem_addRnew_self h ht x
  · rw [mem_addRnew_old x y hyt]
    constructor
    · intro hm; exact Or.inl hm
    · rintro (hm | ⟨hyt', _⟩)
      · exact hm
      · exact absurd hyt' hyt

lemma mem_addRreuse_iff_val {N : Net Name} {S : DLR.Sub Name} {t : Name} (x y : Name) :
    mem (addRreuse N S t) x y ↔ mem N x y ∨ (y = t ∧ x ∈ S.terms) := by
  by_cases hyt : y = t
  · subst hyt
    simpa using mem_addRreuse_self x
  · rw [mem_addRreuse_old x y hyt]
    constructor
    · intro hm; exact Or.inl hm
    · rintro (hm | ⟨hyt', _⟩)
      · exact hm
      · exact absurd hyt' hyt

/-! ### Generic acyclicity extension lemma -/

/-- Adding arcs `u ◁ t` for `u ∈ V_S` to an acyclic `N0` preserves acyclicity
unless some `u ∈ V_S` is reachable from `t` in `N0` (i.e. `t ∈ cl_{N0}(S)`). -/
lemma transgen_extension {N0 : Net Name} {t : Name} {V_S : Finset Name}
    {memM : Name → Name → Prop}
    (hm : ∀ x y, memM x y ↔ mem N0 x y ∨ (y = t ∧ x ∈ V_S))
    {a b : Name} (hab : Relation.TransGen memM a b) :
    Relation.TransGen (mem N0) a b ∨
      (∃ u ∈ V_S, Reach N0 t u) ∨
      (∃ u ∈ V_S, Reach N0 a u ∧ Reach N0 t b) := by
  refine Relation.TransGen.trans_induction_on hab ?_ ?_
  · -- single edge
    intro a b hstep
    rcases (hm a b).1 hstep with hN | ⟨rfl, ha⟩
    · exact Or.inl (Relation.TransGen.single hN)
    · right; right
      -- b = t (after rfl), a ∈ V_S; wait hstep was memM a b with b=t
      exact ⟨a, ha, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · intro a b c h1 h2 ih1 ih2
    rcases ih1 with hN1 | ⟨u1, hu1, hr1⟩ | ⟨u1, hu1, ha1, ht1⟩
    · rcases ih2 with hN2 | ⟨u2, hu2, hr2⟩ | ⟨u2, hu2, hb2, ht2⟩
      · exact Or.inl (Relation.TransGen.trans hN1 hN2)
      · exact Or.inr (Or.inl ⟨u2, hu2, hr2⟩)
      · right; right
        refine ⟨u2, hu2, ?_, ht2⟩
        exact Relation.ReflTransGen.trans hN1.to_reflTransGen hb2
    · exact Or.inr (Or.inl ⟨u1, hu1, hr1⟩)
    · rcases ih2 with hN2 | ⟨u2, hu2, hr2⟩ | ⟨u2, hu2, hb2, ht2⟩
      · right; right
        refine ⟨u1, hu1, ha1, ?_⟩
        exact Relation.ReflTransGen.trans ht1 hN2.to_reflTransGen
      · exact Or.inr (Or.inl ⟨u2, hu2, hr2⟩)
      · -- combine: Reach t u2 from ht1 and hb2
        exact Or.inr (Or.inl ⟨u2, hu2, Relation.ReflTransGen.trans ht1 hb2⟩)

/-- **Acyclicity of an extension**: if `N0` is acyclic and no term of `V_S`
is reachable from `t` in `N0`, then the extended relation is acyclic. -/
lemma acyclic_extension {N0 : Net Name} {t : Name} {V_S : Finset Name}
    {memM : Name → Name → Prop}
    (hm : ∀ x y, memM x y ↔ mem N0 x y ∨ (y = t ∧ x ∈ V_S))
    (hac : Acyclic N0) (hcl : ∀ u ∈ V_S, ¬ Reach N0 t u) :
    ∀ x, ¬ Relation.TransGen memM x x := by
  intro x hx
  rcases transgen_extension hm hx with hcyc | ⟨u, hu, hr⟩ | ⟨u, hu, hr1, hr2⟩
  · exact hac x hcyc
  · exact hcl u hu hr
  · exact hcl u hu (Relation.ReflTransGen.trans hr2 hr1)

/-! ### Applying the extension lemma to `R⁺` and `R⁰` -/

lemma mem_mem_V {N : Net Name} (h : WF N) {x z : Name} (hm : mem N x z) : x ∈ N.V := by
  rcases hm with ⟨S, hS, hx⟩
  by_cases hz : z ∈ N.V
  · exact h.isSub z hz S hS |>.1 hx
  · rw [h.iota_empty z hz] at hS
    exact (Finset.notMem_empty _ hS).elim

lemma reach1_mem_V {N : Net Name} (h : WF N) {x z : Name} (hr : Reach1 N x z) : x ∈ N.V := by
  induction hr using Relation.TransGen.head_induction_on with
  | single hm => exact mem_mem_V h hm
  | head hm _ ih => exact mem_mem_V h hm

lemma acyclic_addRnew {N : Net Name} (h : WF N) (ha : Acyclic N) {S : DLR.Sub Name}
    {t : Name} (hS : IsSub N S) (ht : Fresh N t) : Acyclic (addRnew N S t) := by
  apply acyclic_extension (mem_addRnew_iff_val h ht)
  · exact ha
  · intro u hu hr
    rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨c, htc, hcu⟩
    · exact ht.1 (hS.1 hu)
    · have : t ∈ N.V := mem_mem_V h htc
      exact ht.1 this

lemma acyclic_addRreuse {N : Net Name} (h : WF N) (ha : Acyclic N) {S : DLR.Sub Name}
    {t : Name} (_hS : IsSub N S) (hnotcl : ¬ cl N S t) : Acyclic (addRreuse N S t) := by
  apply acyclic_extension (memM := fun x y => mem (addRreuse N S t) x y)
    (mem_addRreuse_iff_val (N := N) (S := S) (t := t))
  · exact ha
  · intro u hu hr
    exact hnotcl ⟨u, hu, hr⟩

/-- **R1 necessity, condition (c):** acyclicity is preserved by every step. -/
theorem acyclic_preserved {N N' : Net Name} (h : WF N) (ha : Acyclic N)
    (hs : Step N N') : Acyclic N' := by
  induction hs with
  | d1 hV a b d ha' hb' hd' hab hda hdb =>
      exact acyclic_addD h ha ha' hb' hab
  | d x hx a b d ha' hb' hd' hab hda hdb =>
      exact acyclic_addD h ha ha' hb' hab
  | link a b ha' hb' l hl =>
      exact acyclic_addL ha
  | rNew S t hS hne ht =>
      exact acyclic_addRnew h ha hS ht
  | rReuse S t hS hne tV tne hnotin hcl =>
      exact acyclic_addRreuse h ha hS hcl

end DLR

/-! ===== from Reachable.lean ===== -/

/-!
# Reachable networks satisfy the three conditions

Combining the base case (the empty network) with preservation along `Step`.
This proves the necessity direction of R1 for every network reachable by a
finite sequence of steps from the empty network.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma emptyNet_matching (Name : Type) [DecidableEq Name] : Matching (emptyNet Name) := by
  intro x hx
  simp [emptyNet] at hx

lemma emptyNet_ihe (Name : Type) [DecidableEq Name] : InternalsHaveEdges (emptyNet Name) := by
  intro x S hS
  simp [emptyNet] at hS

lemma emptyNet_acyclic (Name : Type) [DecidableEq Name] : Acyclic (emptyNet Name) := by
  intro x hx
  have hmem : ∀ y z, ¬ mem (emptyNet Name) y z := by
    intro y z hm
    rcases hm with ⟨S, hS, hy⟩
    simp [emptyNet] at hS
  have hall : ∀ a b, ∀ h : Relation.TransGen (fun u v => mem (emptyNet Name) u v) a b, False := by
    intro a b h
    induction h with
    | single hm => exact hmem _ _ hm
    | tail _ hm ih => exact ih
  exact hall x x hx

/-! `Reachable` is defined in `Spec.lean`. -/

/-- **R1 necessity for reachable networks.** -/
theorem reachable_conditions {N : Net Name} (hr : Reachable N) :
    WF N ∧ Matching N ∧ InternalsHaveEdges N ∧ Acyclic N := by
  unfold Reachable at hr
  induction hr with
  | refl =>
      exact ⟨emptyNet_WF Name, emptyNet_matching Name, emptyNet_ihe Name, emptyNet_acyclic Name⟩
  | tail _ hstep ih =>
      rcases ih with ⟨hwf, hm, hi, ha⟩
      exact ⟨WF_step hwf hstep, matching_preserved hwf hm hstep,
        ihe_preserved hi hstep, acyclic_preserved hwf ha hstep⟩

end DLR
