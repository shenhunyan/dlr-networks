import DLR.Steps

/-! ===== from A2Aux.lean ===== -/

/-!
# Auxiliary lemmas for R1 sufficiency (construction A2)

Degree facts for matching networks, existence of a member-minimal term in a
nonempty set of terms, and cardinality helpers for the construction measure.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Degree facts -/

lemma diffDegree_pos_of_mem {N : Net Name} {d : Name} (hd : d ∈ N.ED) {x : Name}
    (hx : x ∈ N.endD d) : 0 < diffDegree N x := by
  unfold diffDegree
  rw [Finset.card_pos]
  exact ⟨d, Finset.mem_filter.mpr ⟨hd, by simp [hx]⟩⟩

lemma diffDegree_eq_one_of_iota_empty {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hi : N.iota x = ∅) : diffDegree N x = 1 := by
  rcases hm x hx with h | h
  · exact h.2
  · exact absurd hi h.1

lemma iota_empty_of_diffDegree_pos {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hpos : 0 < diffDegree N x) : N.iota x = ∅ := by
  rcases hm x hx with h | h
  · exact h.1
  · exact absurd hpos (by rw [h.2]; exact Nat.lt_irrefl 0)

lemma iota_ne_empty_of_diffDegree_zero {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hzero : diffDegree N x = 0) : N.iota x ≠ ∅ := by
  rcases hm x hx with h | h
  · exact absurd h.2 (by rw [hzero]; exact Nat.zero_ne_one)
  · exact h.1

/-- Under `Matching`, a term `x ∈ V` is incident with at most one difference edge. -/
lemma endD_unique {N : Net Name} (hm : Matching N) {x d e : Name}
    (hx : x ∈ N.V) (hd : d ∈ N.ED) (hxd : x ∈ N.endD d)
    (he : e ∈ N.ED) (hxe : x ∈ N.endD e) : e = d := by
  have hpos : 0 < diffDegree N x := diffDegree_pos_of_mem hd hxd
  have hi : N.iota x = ∅ := iota_empty_of_diffDegree_pos hm hx hpos
  have hdeg : diffDegree N x = 1 := diffDegree_eq_one_of_iota_empty hm hx hi
  unfold diffDegree at hdeg
  obtain ⟨d0, hd0⟩ := Finset.card_eq_one.mp hdeg
  have hd_f : d ∈ N.ED.filter (fun e => decide (x ∈ N.endD e)) :=
    Finset.mem_filter.mpr ⟨hd, by simp [hxd]⟩
  have he_f : e ∈ N.ED.filter (fun e => decide (x ∈ N.endD e)) :=
    Finset.mem_filter.mpr ⟨he, by simp [hxe]⟩
  rw [hd0] at hd_f he_f
  simp only [Finset.mem_singleton] at hd_f he_f
  exact he_f.trans hd_f.symm

/-- Every difference edge has distinct endpoints with empty internal sets. -/
lemma endD_endpoints_iota_empty {N : Net Name} (h : WF N) (hm : Matching N)
    {d : Name} (hd : d ∈ N.ED) :
    ∃ a b, a ≠ b ∧ N.endD d = {a, b} ∧ a ∈ N.V ∧ b ∈ N.V ∧
      N.iota a = ∅ ∧ N.iota b = ∅ := by
  obtain ⟨a, b, hab, hdab⟩ := Finset.card_eq_two.mp (h.endD_card d hd)
  have haV : a ∈ N.V := h.endD_sub d hd (by simp [hdab])
  have hbV : b ∈ N.V := h.endD_sub d hd (by simp [hdab])
  have ha0 : N.iota a = ∅ := iota_empty_of_diffDegree_pos hm haV
    (diffDegree_pos_of_mem hd (by simp [hdab]))
  have hb0 : N.iota b = ∅ := iota_empty_of_diffDegree_pos hm hbV
    (diffDegree_pos_of_mem hd (by simp [hdab]))
  exact ⟨a, b, hab, hdab, haV, hbV, ha0, hb0⟩

/-- Every term with an empty internal set is incident with some difference edge. -/
lemma exists_endD_of_iota_empty {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hi : N.iota x = ∅) :
    ∃ d ∈ N.ED, x ∈ N.endD d := by
  have hdeg : diffDegree N x = 1 := diffDegree_eq_one_of_iota_empty hm hx hi
  unfold diffDegree at hdeg
  obtain ⟨d0, hd0⟩ := Finset.card_eq_one.mp hdeg
  have hmem : d0 ∈ N.ED.filter (fun e => decide (x ∈ N.endD e)) := by
    rw [hd0]; simp
  rw [Finset.mem_filter] at hmem
  refine ⟨d0, hmem.1, ?_⟩
  simpa using hmem.2

/-- A term with an empty internal set can only be an endpoint of a difference
edge incident with it. -/
lemma endD_singleton_of_iota_empty {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hi : N.iota x = ∅) :
    ∃ d, diffDegree N x = 1 ∧
      ∀ e ∈ N.ED, x ∈ N.endD e ↔ e = d := by
  obtain ⟨d, hd, hxd⟩ := exists_endD_of_iota_empty hm hx hi
  exact ⟨d, diffDegree_eq_one_of_iota_empty hm hx hi,
    fun e he => ⟨fun hxe => endD_unique hm hx hd hxd he hxe, fun h => h ▸ hxd⟩⟩

/-! ### Member-minimal term in a nonempty set -/

/-- In a finite acyclic network, every nonempty set of terms has a term with no
member inside the set. -/
lemma exists_mem_minimal {N : Net Name} (h : WF N) (ha : Acyclic N)
    {W : Finset Name} (hW : W.Nonempty) (hWV : W ⊆ N.V) :
    ∃ t ∈ W, ∀ y, mem N y t → y ∉ W := by
  have : Fintype {x // x ∈ N.V} := Finset.fintypeCoeSort N.V
  let r : {x // x ∈ N.V} → {x // x ∈ N.V} → Prop := fun a b => Reach1 N a.1 b.1
  have hTrans : IsTrans {x // x ∈ N.V} r :=
    ⟨fun _ _ _ hab hbc => Relation.TransGen.trans hab hbc⟩
  have hIrrefl : Std.Irrefl r :=
    ⟨fun a hh => ha a.1 hh⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let s : Set {x // x ∈ N.V} := {x | x.1 ∈ W}
  have hne : s.Nonempty := by
    rcases hW with ⟨w, hw⟩
    exact ⟨⟨w, hWV hw⟩, hw⟩
  obtain ⟨⟨t, htV⟩, htW, hmin⟩ := wf.has_min s hne
  refine ⟨t, htW, ?_⟩
  intro y hyt hyW
  have hyV : y ∈ N.V := mem_mem_V h hyt
  have hr : r ⟨y, hyV⟩ ⟨t, htV⟩ := Relation.TransGen.single hyt
  exact hmin ⟨y, hyV⟩ hyW hr

/-! ### Cardinality helpers for the construction measure -/

lemma card_sdiff_insert_of_mem {S T : Finset Name} {a : Name}
    (hTS : T ⊆ S) (haS : a ∈ S) (haT : a ∉ T) :
    (S \ insert a T).card + 1 = (S \ T).card := by
  have hsub : insert a T ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haS
    · exact hTS hx
  have h1 : (S \ insert a T).card + (insert a T).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have h2 : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
  have h3 : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem haT
  omega

lemma sdiff_insert_eq {S T : Finset Name} {a : Name} (haS : a ∈ S) (haT : a ∉ T) :
    S \ T = insert a (S \ insert a T) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_sdiff] at hx
    by_cases hxa : x = a
    · rw [hxa]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_insert]
      refine Or.inr ?_
      rw [Finset.mem_sdiff]
      refine ⟨hx.1, ?_⟩
      intro hxin
      rcases Finset.mem_insert.mp hxin with h' | h
      · exact hxa h'
      · exact hx.2 h
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Finset.mem_sdiff]
      exact ⟨haS, haT⟩
    · rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_sdiff]
      exact ⟨hx.1, fun hT => hx.2 (Finset.mem_insert_of_mem hT)⟩

lemma reflTransGen_eq_or_transGen {r : Name → Name → Prop} {a b : Name}
    (h : Relation.ReflTransGen r a b) : a = b ∨ Relation.TransGen r a b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with rfl | htr
      · exact Or.inr (Relation.TransGen.single hstep)
      · exact Or.inr (Relation.TransGen.trans htr (Relation.TransGen.single hstep))


lemma endD_not_share {N : Net Name} (h : WF N) (hm : Matching N) {d d' : Name}
    (hd : d ∈ N.ED) (hd' : d' ∈ N.ED) (hne : d' ≠ d)
    {a b a' b' : Name} (h1 : N.endD d = {a, b}) (h2 : N.endD d' = {a', b'}) :
    a' ≠ a ∧ a' ≠ b ∧ b' ≠ a ∧ b' ≠ b := by
  have haV : a ∈ N.V := h.endD_sub d hd (by simp [h1])
  have hbV : b ∈ N.V := h.endD_sub d hd (by simp [h1])
  have haV' : a' ∈ N.V := h.endD_sub d' hd' (by simp [h2])
  have hbV' : b' ∈ N.V := h.endD_sub d' hd' (by simp [h2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h'
    have hmem : a' ∈ N.endD d' := by rw [h2]; simp
    exact hne (endD_unique hm haV' hd' hmem hd (by rw [h1, h']; simp)).symm
  · intro h'
    have hmem : a' ∈ N.endD d' := by rw [h2]; simp
    exact hne (endD_unique hm haV' hd' hmem hd (by rw [h1, h']; simp)).symm
  · intro h'
    have hmem : b' ∈ N.endD d' := by rw [h2]; simp
    exact hne (endD_unique hm hbV' hd' hmem hd (by rw [h1, h']; simp)).symm
  · intro h'
    have hmem : b' ∈ N.endD d' := by rw [h2]; simp
    exact hne (endD_unique hm hbV' hd' hmem hd (by rw [h1, h']; simp)).symm

lemma not_mem_endD_of_iota_ne_empty {N : Net Name} (hm : Matching N) {x : Name}
    (hx : x ∈ N.V) (hne : N.iota x ≠ ∅) {d : Name} (hd : d ∈ N.ED) :
    x ∉ N.endD d := by
  intro hxmem
  have hpos : 0 < diffDegree N x := diffDegree_pos_of_mem hd hxmem
  rcases hm x hx with h | h
  · exact hne h.1
  · rw [h.2] at hpos; exact Nat.lt_irrefl 0 hpos

end DLR

/-! ===== from SubNet.lean ===== -/

/-!
# Partial networks inside a target and the construction measure

For R1 sufficiency we construct a network by legal steps from the empty
network, always staying inside the target `N`.  `SubNet M N` records that the
current network `M` uses only names, edges and internals of `N`, with agreeing
endpoint maps.  `measure N M` counts what is still missing.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-- `M` is a partial copy of `N`: terms, edges and internals are subsets of
those of `N`, and endpoint maps agree on the edges present in `M`. -/
structure SubNet (M N : Net Name) : Prop where
  V_sub : M.V ⊆ N.V
  ED_sub : M.ED ⊆ N.ED
  EL_sub : M.EL ⊆ N.EL
  endD_agree : ∀ e ∈ M.ED, M.endD e = N.endD e
  endL_agree : ∀ e ∈ M.EL, M.endL e = N.endL e
  iota_sub : ∀ x, M.iota x ⊆ N.iota x

lemma SubNet.refl (N : Net Name) : SubNet N N where
  V_sub := subset_rfl
  ED_sub := subset_rfl
  EL_sub := subset_rfl
  endD_agree := fun _ _ => rfl
  endL_agree := fun _ _ => rfl
  iota_sub := fun _ => subset_rfl

lemma SubNet.mem {M N : Net Name} (hs : SubNet M N) {y x : Name}
    (hm : mem M y x) : mem N y x := by
  rcases hm with ⟨S, hS, hy⟩
  exact ⟨S, hs.iota_sub x hS, hy⟩

lemma SubNet.reach {M N : Net Name} (hs : SubNet M N) {y x : Name}
    (h : Reach M y x) : Reach N y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (hs.mem hm)

lemma SubNet.reach1 {M N : Net Name} (hs : SubNet M N) {y x : Name}
    (h : Reach1 M y x) : Reach1 N y x := by
  induction h with
  | single hm => exact Relation.TransGen.single (hs.mem hm)
  | tail _ hm ih => exact Relation.TransGen.tail ih (hs.mem hm)

/-- If `M` stays inside a well-formed `N`, a term of `N` not in `M.V` is fresh
for `M`. -/
lemma fresh_of_notMem_V {M N : Net Name} (hN : WF N) (hs : SubNet M N) {x : Name}
    (hxN : x ∈ N.V) (hxM : x ∉ M.V) : Fresh M x := by
  refine ⟨hxM, ?_, ?_⟩
  · intro hx
    exact (Finset.disjoint_left.mp hN.disj_V_ED hxN) (hs.ED_sub hx)
  · intro hx
    exact (Finset.disjoint_left.mp hN.disj_V_EL hxN) (hs.EL_sub hx)

/-- An edge name of `N` that is not a term/edge of `M` and is not a term of
`N` is fresh for `M`. -/
lemma fresh_of_edge {M N : Net Name} (hN : WF N) (hs : SubNet M N) {l : Name}
    (hlV : l ∉ N.V) (hlM : l ∉ M.ED) (hlL : l ∉ M.EL) : Fresh M l := by
  refine ⟨?_, hlM, hlL⟩
  intro hx
  exact hlV (hs.V_sub hx)

/-- Transfer of `IsSub` from `N` to `M`, provided the terms and edges used lie in
`M`. -/
lemma isSub_of_N {M N : Net Name} (hs : SubNet M N) {S : Sub Name}
    (hterms : S.terms ⊆ M.V) (hedges : S.edges ⊆ M.ED ∪ M.EL)
    (hN : IsSub N S) : IsSub M S := by
  rcases hN with ⟨_, _, hD, hL⟩
  refine ⟨hterms, hedges, ?_, ?_⟩
  · intro e he heD
    rw [hs.endD_agree e heD]
    exact hD e he (hs.ED_sub heD)
  · intro e he heL
    rw [hs.endL_agree e heL]
    exact hL e he (hs.EL_sub heL)

/-- If an edge of `N` is missing from `M`, neither of its endpoints is a term
of `M` (using matching in both networks). -/
lemma endpoints_notMem_of_edge_missing {M N : Net Name} (hN : WF N) (hmN : Matching N)
    (hs : SubNet M N) (hM : WF M) (hmM : Matching M)
    {a b d : Name} (hdN : d ∈ N.ED) (hdab : N.endD d = {a, b})
    (hdM : d ∉ M.ED) : a ∉ M.V ∧ b ∉ M.V := by
  have hend := endD_endpoints_iota_empty hN hmN hdN
  rcases hend with ⟨a', b', hab', hdab', ha'V, hb'V, ha'0, hb'0⟩
  rw [hdab] at hdab'
  have ha_eq : a = a' ∨ a = b' := by
    have : a ∈ ({a', b'} : Finset Name) := by rw [← hdab']; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have hb_eq : b = a' ∨ b = b' := by
    have : b ∈ ({a', b'} : Finset Name) := by rw [← hdab']; simp
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  have haN : a ∈ N.V := by
    rcases ha_eq with h | h <;> rw [h] <;> assumption
  have hbN : b ∈ N.V := by
    rcases hb_eq with h | h <;> rw [h] <;> assumption
  have hiaN : N.iota a = ∅ := by
    rcases ha_eq with h | h <;> rw [h] <;> assumption
  have hibN : N.iota b = ∅ := by
    rcases hb_eq with h | h <;> rw [h] <;> assumption
  have key : ∀ x ∈ ({a, b} : Finset Name), x ∉ M.V := by
    intro x hx
    have hxN : x ∈ N.V := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hx0 : N.iota x = ∅ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    intro hxM
    have hMx0 : M.iota x = ∅ := by
      have hsub := hs.iota_sub x
      exact Finset.subset_empty.mp (hsub.trans (by rw [hx0]))
    obtain ⟨e, heM, hxeM⟩ := exists_endD_of_iota_empty hmM hxM hMx0
    have heN : e ∈ N.ED := hs.ED_sub heM
    have hxeN : x ∈ N.endD e := by
      rw [← hs.endD_agree e heM]; exact hxeM
    have hdeg : diffDegree N x = 1 := diffDegree_eq_one_of_iota_empty hmN hxN hx0
    have heq : e = d := endD_unique hmN hxN hdN
      (by rw [hdab]; exact hx) heN hxeN
    exact hdM (heq ▸ heM)
  exact ⟨key a (by simp), key b (by simp)⟩

/-! ### Measure: how much is still missing -/

/-- Number of terms, difference edges, link edges and internal entries of `N`
that `M` does not yet contain. -/
def measure (N M : Net Name) : Nat :=
  (N.V \ M.V).card + (N.ED \ M.ED).card + (N.EL \ M.EL).card +
    ∑ x ∈ N.V, (N.iota x \ M.iota x).card

lemma measure_eq_zero_iff {N M : Net Name} (hN : WF N) (hM : WF M)
    (hs : SubNet M N) :
    measure N M = 0 ↔
      M.V = N.V ∧ M.ED = N.ED ∧ M.EL = N.EL ∧ ∀ x, M.iota x = N.iota x := by
  unfold measure
  constructor
  · intro h
    have h1 : (N.V \ M.V).card = 0 := by omega
    have h2 : (N.ED \ M.ED).card = 0 := by omega
    have h3 : (N.EL \ M.EL).card = 0 := by omega
    have h4 : (∑ x ∈ N.V, (N.iota x \ M.iota x).card) = 0 := by omega
    have hVe : N.V \ M.V = ∅ := Finset.card_eq_zero.mp h1
    have hEDe : N.ED \ M.ED = ∅ := Finset.card_eq_zero.mp h2
    have hELe : N.EL \ M.EL = ∅ := Finset.card_eq_zero.mp h3
    have hVeq : M.V = N.V := by
      apply Finset.Subset.antisymm (hs.V_sub)
      intro x hx
      by_contra hxM
      exact (Finset.notMem_empty x) (hVe ▸ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩))
    have hEDeq : M.ED = N.ED := by
      apply Finset.Subset.antisymm (hs.ED_sub)
      intro x hx
      by_contra hxM
      exact (Finset.notMem_empty x) (hEDe ▸ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩))
    have hELeq : M.EL = N.EL := by
      apply Finset.Subset.antisymm (hs.EL_sub)
      intro x hx
      by_contra hxM
      exact (Finset.notMem_empty x) (hELe ▸ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩))
    refine ⟨hVeq, hEDeq, hELeq, ?_⟩
    intro x
    have hsum0 := h4
    have hnonneg : ∀ y ∈ N.V, (N.iota y \ M.iota y).card = 0 := by
      have := (Finset.sum_eq_zero_iff.mp hsum0)
      exact this
    by_cases hxV : x ∈ N.V
    · have hzero := hnonneg x hxV
      have hd : N.iota x \ M.iota x = ∅ := Finset.card_eq_zero.mp hzero
      apply Finset.Subset.antisymm
      · exact hs.iota_sub x
      · intro y hy
        by_contra hyM
        exact (Finset.notMem_empty y) (hd ▸ Finset.mem_sdiff.mpr ⟨hy, hyM⟩)
    · have hxM : x ∉ M.V := fun h => hxV (hs.V_sub h)
      rw [hM.iota_empty x hxM, hN.iota_empty x hxV]
  · rintro ⟨hV, hED, hEL, hi⟩
    rw [hV, hED, hEL]
    simp [hi]

end DLR

/-! ===== from Measure.lean ===== -/

/-!
# Measure decreases along every constructed step inside `N`
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma SubNet.iota_eq_empty_of_N_empty {M N : Net Name} (hs : SubNet M N) {x : Name}
    (h : N.iota x = ∅) : M.iota x = ∅ :=
  Finset.subset_empty.mp (by rw [← h]; exact hs.iota_sub x)

lemma card_sdiff_insert2_of_mem {S T : Finset Name} {a b : Name}
    (hTS : T ⊆ S) (haS : a ∈ S) (haT : a ∉ T)
    (hbS : b ∈ S) (hbT : b ∉ T) (hab : a ≠ b) :
    (S \ insert a (insert b T)).card + 2 = (S \ T).card := by
  have hsub1 : insert b T ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hbS
    · exact hTS hx
  have ha_in : a ∈ insert a (insert b T) := Finset.mem_insert_self _ _
  have ha_notin : a ∉ insert b T := by
    intro h
    rcases Finset.mem_insert.mp h with h' | h'
    · exact hab h'
    · exact haT h'
  have h1 : (S \ insert a (insert b T)).card + 1 = (S \ insert b T).card :=
    card_sdiff_insert_of_mem hsub1 haS ha_notin
  have h2 : (S \ insert b T).card + 1 = (S \ T).card :=
    card_sdiff_insert_of_mem hTS hbS hbT
  omega

/-- Splitting a sum over `N.V` at a single point `t ∈ N.V` when the value at `t`
goes down by exactly one. -/
lemma sum_split_point (N : Net Name) (t : Name) (ht : t ∈ N.V) (f g : Name → Nat)
    (h : ∀ x ∈ N.V, x ≠ t → f x = g x) (htf : f t + 1 = g t) :
    (∑ x ∈ N.V, f x) + 1 = (∑ x ∈ N.V, g x) := by
  have hf := Finset.sum_erase_add N.V f ht
  have hg := Finset.sum_erase_add N.V g ht
  have hs : ∑ x ∈ N.V.erase t, f x = ∑ x ∈ N.V.erase t, g x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
  rw [hs] at hf
  omega

lemma measure_addD_lt {M N : Net Name} {a b d : Name}
    (hs : SubNet M N) (hdN : d ∈ N.ED) (hdM : d ∉ M.ED)
    (hdab : N.endD d = {a, b}) (hab : a ≠ b)
    (haM : a ∉ M.V) (hbM : b ∉ M.V)
    (haN : a ∈ N.V) (hbN : b ∈ N.V)
    (hia : N.iota a = ∅) (hib : N.iota b = ∅) :
    measure N (addD M a b d) < measure N M := by
  have hMa : M.iota a = ∅ := hs.iota_eq_empty_of_N_empty hia
  have hMb : M.iota b = ∅ := hs.iota_eq_empty_of_N_empty hib
  have hV : (N.V \ (addD M a b d).V).card + 2 = (N.V \ M.V).card := by
    rw [addD_V]
    exact card_sdiff_insert2_of_mem hs.V_sub haN haM hbN hbM hab
  have hED : (N.ED \ (addD M a b d).ED).card + 1 = (N.ED \ M.ED).card := by
    rw [addD_ED]
    exact card_sdiff_insert_of_mem hs.ED_sub hdN hdM
  have hEL : N.EL \ (addD M a b d).EL = N.EL \ M.EL := by rw [addD_EL]
  have hsum : (∑ x ∈ N.V, (N.iota x \ (addD M a b d).iota x).card) =
      (∑ x ∈ N.V, (N.iota x \ M.iota x).card) := by
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    by_cases hxa : x = a
    · subst hxa
      rw [addD_iota, Function.update_of_ne hab, Function.update_self, hMa]
    · by_cases hxb : x = b
      · subst hxb
        rw [addD_iota, Function.update_self, hMb]
      · rw [addD_iota, Function.update_of_ne hxb, Function.update_of_ne hxa]
  unfold measure
  rw [hEL, hsum]
  omega

lemma measure_addL_lt {M N : Net Name} {a b l : Name}
    (hs : SubNet M N) (hlN : l ∈ N.EL) (hlM : l ∉ M.EL) :
    measure N (addL M a b l) < measure N M := by
  have hV : N.V \ (addL M a b l).V = N.V \ M.V := by rw [addL_V]
  have hED : N.ED \ (addL M a b l).ED = N.ED \ M.ED := by rw [addL_ED]
  have hEL : (N.EL \ (addL M a b l).EL).card + 1 = (N.EL \ M.EL).card := by
    rw [addL_EL]
    exact card_sdiff_insert_of_mem hs.EL_sub hlN hlM
  have hsum : (∑ x ∈ N.V, (N.iota x \ (addL M a b l).iota x).card) =
      (∑ x ∈ N.V, (N.iota x \ M.iota x).card) := by
    apply Finset.sum_congr rfl; intro x hx
    rw [addL_iota]
  unfold measure
  rw [hV, hED, hsum]
  omega

lemma measure_addRnew_lt {M N : Net Name} {S : Sub Name} {t : Name}
    (hM : WF M) (hs : SubNet M N) (htV : t ∈ N.V) (htM : t ∉ M.V)
    (hSN : S ∈ N.iota t) :
    measure N (addRnew M S t) < measure N M := by
  have hMiota : M.iota t = ∅ := hM.iota_empty t htM
  have hV : (N.V \ (addRnew M S t).V).card + 1 = (N.V \ M.V).card := by
    rw [addRnew_V]
    exact card_sdiff_insert_of_mem hs.V_sub htV htM
  have hED : N.ED \ (addRnew M S t).ED = N.ED \ M.ED := by rw [addRnew_ED]
  have hEL : N.EL \ (addRnew M S t).EL = N.EL \ M.EL := by rw [addRnew_EL]
  have hsum : (∑ x ∈ N.V, (N.iota x \ (addRnew M S t).iota x).card) + 1 =
      (∑ x ∈ N.V, (N.iota x \ M.iota x).card) := by
    apply sum_split_point N t htV
    · intro x hx hxt
      rw [addRnew_iota, Function.update_of_ne hxt]
    · rw [addRnew_iota, Function.update_self]
      rw [show ({S} : Finset (Sub Name)) = insert S ∅ from rfl]
      rw [hMiota]
      simpa using card_sdiff_insert_of_mem (Finset.empty_subset _) hSN (Finset.notMem_empty _)
  unfold measure
  rw [hED, hEL]
  omega

lemma measure_addRreuse_lt {M N : Net Name} {S : Sub Name} {t : Name}
    (hN : WF N) (hs : SubNet M N) (hSN : S ∈ N.iota t) (hSM : S ∉ M.iota t) :
    measure N (addRreuse M S t) < measure N M := by
  have hV : N.V \ (addRreuse M S t).V = N.V \ M.V := by rw [addRreuse_V]
  have hED : N.ED \ (addRreuse M S t).ED = N.ED \ M.ED := by rw [addRreuse_ED]
  have hEL : N.EL \ (addRreuse M S t).EL = N.EL \ M.EL := by rw [addRreuse_EL]
  have hsum : (∑ x ∈ N.V, (N.iota x \ (addRreuse M S t).iota x).card) + 1 =
      (∑ x ∈ N.V, (N.iota x \ M.iota x).card) := by
    have htV : t ∈ N.V := by
      by_contra htn
      have h0 := hN.iota_empty t htn
      rw [h0] at hSN
      exact Finset.notMem_empty _ hSN
    apply sum_split_point N t htV
    · intro x hx hxt
      rw [addRreuse_iota, Function.update_of_ne hxt]
    · rw [addRreuse_iota, Function.update_self]
      exact card_sdiff_insert_of_mem (hs.iota_sub t) hSN hSM
  unfold measure
  rw [hV, hED, hEL]
  omega

end DLR

/-! ===== from SubNetStep.lean ===== -/

/-!
# `SubNet` is preserved by each construction step
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma SubNet.addD {M N : Net Name} (hs : SubNet M N) {a b d : Name}
    (haN : a ∈ N.V) (hbN : b ∈ N.V) (hdN : d ∈ N.ED) (hdM : d ∉ M.ED)
    (hdab : N.endD d = {a, b}) (hab : a ≠ b)
    (hia : N.iota a = ∅) (hib : N.iota b = ∅) :
    SubNet (addD M a b d) N where
  V_sub := by
    intro x hx
    rw [addD_V] at hx
    rcases Finset.mem_insert.mp hx with h1 | hx
    · rw [h1]; exact haN
    · rcases Finset.mem_insert.mp hx with h2 | hx
      · rw [h2]; exact hbN
      · exact hs.V_sub hx
  ED_sub := by
    intro e he
    rw [addD_ED] at he
    rcases Finset.mem_insert.mp he with h1 | he
    · rw [h1]; exact hdN
    · exact hs.ED_sub he
  EL_sub := by
    intro e he
    rw [addD_EL] at he
    exact hs.EL_sub he
  endD_agree := by
    intro e he
    rw [addD_ED] at he
    rcases Finset.mem_insert.mp he with h1 | he
    · subst h1
      rw [addD_endD, Function.update_self, hdab]
    · have hne : e ≠ d := by intro h'; exact hdM (h' ▸ he)
      rw [addD_endD, Function.update_of_ne hne]
      exact hs.endD_agree e he
  endL_agree := by
    intro e he
    rw [addD_EL] at he
    exact hs.endL_agree e he
  iota_sub := by
    intro x
    rw [addD_iota]
    by_cases hxa : x = a
    · subst hxa
      rw [Function.update_of_ne hab, Function.update_self, hia]
    · by_cases hxb : x = b
      · subst hxb
        rw [Function.update_self, hib]
      · rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
        exact hs.iota_sub x

lemma SubNet.addL {M N : Net Name} (hs : SubNet M N) {a b l : Name}
    (hlN : l ∈ N.EL) (hlM : l ∉ M.EL) (hend : N.endL l = ({a, b} : Multiset Name)) :
    SubNet (addL M a b l) N where
  V_sub := by intro x hx; rw [addL_V] at hx; exact hs.V_sub hx
  ED_sub := by intro e he; rw [addL_ED] at he; exact hs.ED_sub he
  EL_sub := by
    intro e he
    rw [addL_EL] at he
    rcases Finset.mem_insert.mp he with h1 | he
    · rw [h1]; exact hlN
    · exact hs.EL_sub he
  endD_agree := by intro e he; rw [addL_ED] at he; exact hs.endD_agree e he
  endL_agree := by
    intro e he
    rw [addL_EL] at he
    rcases Finset.mem_insert.mp he with h1 | he
    · subst h1
      rw [addL_endL, Function.update_self, hend]
    · have hne : e ≠ l := by intro h'; exact hlM (h' ▸ he)
      rw [addL_endL, Function.update_of_ne hne]
      exact hs.endL_agree e he
  iota_sub := by intro x; rw [addL_iota]; exact hs.iota_sub x

lemma SubNet.addRnew {M N : Net Name} (hs : SubNet M N) {S : Sub Name} {t : Name}
    (htN : t ∈ N.V) (hSN : S ∈ N.iota t) :
    SubNet (addRnew M S t) N where
  V_sub := by
    intro x hx
    rw [addRnew_V] at hx
    rcases Finset.mem_insert.mp hx with h1 | hx
    · rw [h1]; exact htN
    · exact hs.V_sub hx
  ED_sub := by intro e he; rw [addRnew_ED] at he; exact hs.ED_sub he
  EL_sub := by intro e he; rw [addRnew_EL] at he; exact hs.EL_sub he
  endD_agree := by intro e he; rw [addRnew_ED] at he; exact hs.endD_agree e he
  endL_agree := by intro e he; rw [addRnew_EL] at he; exact hs.endL_agree e he
  iota_sub := by
    intro x
    rw [addRnew_iota]
    by_cases hxt : x = t
    · subst hxt
      rw [Function.update_self]
      intro y hy
      rw [Finset.mem_singleton] at hy
      rw [hy]
      exact hSN
    · rw [Function.update_of_ne hxt]
      exact hs.iota_sub x

lemma SubNet.addRreuse {M N : Net Name} (hs : SubNet M N) {S : Sub Name} {t : Name}
    (hSN : S ∈ N.iota t) :
    SubNet (addRreuse M S t) N where
  V_sub := by intro x hx; rw [addRreuse_V] at hx; exact hs.V_sub hx
  ED_sub := by intro e he; rw [addRreuse_ED] at he; exact hs.ED_sub he
  EL_sub := by intro e he; rw [addRreuse_EL] at he; exact hs.EL_sub he
  endD_agree := by intro e he; rw [addRreuse_ED] at he; exact hs.endD_agree e he
  endL_agree := by intro e he; rw [addRreuse_EL] at he; exact hs.endL_agree e he
  iota_sub := by
    intro x
    rw [addRreuse_iota]
    by_cases hxt : x = t
    · subst hxt
      rw [Function.update_self]
      intro y hy
      rcases Finset.mem_insert.mp hy with h1 | hy
      · rw [h1]; exact hSN
      · exact hs.iota_sub x hy
    · rw [Function.update_of_ne hxt]
      exact hs.iota_sub x

end DLR

/-! ===== from Rank.lean ===== -/

/-!
# Rank of a term in a well-formed acyclic network

Turns R1 sufficiency into induction on a natural number: every member of a
term has strictly smaller rank.  Rank is defined by well-founded recursion on
the acyclic membership relation, for terms in `V`, and extended by `0` outside.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-- The finite set of members of `x` in `N`. -/
def members (N : Net Name) (x : Name) : Finset Name :=
  (N.iota x).biUnion (fun S => S.terms)

lemma mem_members {N : Net Name} {y x : Name} :
    y ∈ members N x ↔ mem N y x := by
  unfold members mem
  rw [Finset.mem_biUnion]

lemma mem_of_members {N : Net Name} {y x : Name} (h : y ∈ members N x) :
    mem N y x := mem_members.mp h

lemma members_of_mem {N : Net Name} {y x : Name} (h : mem N y x) :
    y ∈ members N x := mem_members.mpr h

lemma members_subset_V {N : Net Name} (h : WF N) {y x : Name}
    (hy : y ∈ members N x) : y ∈ N.V := by
  rw [mem_members] at hy
  rcases hy with ⟨S, hS, hx⟩
  by_cases hxV : x ∈ N.V
  · exact (h.isSub x hxV S hS).1 hx
  · rw [h.iota_empty x hxV] at hS
    exact (Finset.notMem_empty _ hS).elim

/-- Well-foundedness of `Reach1 N` on `N.V`, from acyclicity. -/
lemma wf_reach1_subtype {N : Net Name} (ha : Acyclic N) :
    WellFounded (fun (a b : {x // x ∈ N.V}) => Reach1 N a.1 b.1) := by
  have : Fintype {x // x ∈ N.V} := Finset.fintypeCoeSort N.V
  have hT : IsTrans {x // x ∈ N.V} (fun a b => Reach1 N a.1 b.1) :=
    ⟨fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2⟩
  have hI : Std.Irrefl (fun (a b : {x // x ∈ N.V}) => Reach1 N a.1 b.1) :=
    ⟨fun a h => ha a.1 h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Recursive definition of rank on `N.V`. -/
noncomputable def rankAux (N : Net Name) (h : WF N) (ha : Acyclic N)
    (x : {x // x ∈ N.V}) : Nat :=
  WellFounded.fix (wf_reach1_subtype (N := N) ha)
    (fun (x : {x // x ∈ N.V}) (rec : ∀ (y : {x // x ∈ N.V}), Reach1 N y.1 x.1 → Nat) =>
      if N.iota x.1 = ∅ then 0
      else 1 + (members N x.1).attach.sup (fun y =>
        rec ⟨y.1, members_subset_V h y.2⟩ (Relation.TransGen.single (mem_of_members y.2)))) x

lemma rankAux_def (N : Net Name) (h : WF N) (ha : Acyclic N)
    (x : {x // x ∈ N.V}) :
    rankAux N h ha x =
      if N.iota x.1 = ∅ then 0
      else 1 + (members N x.1).attach.sup (fun y =>
        rankAux N h ha ⟨y.1, members_subset_V h y.2⟩) := by
  unfold rankAux
  rw [WellFounded.fix_eq]

/-- Rank of a term; `0` outside `N.V`. -/
noncomputable def rank (N : Net Name) (h : WF N) (ha : Acyclic N) (x : Name) : Nat :=
  if hx : x ∈ N.V then rankAux N h ha ⟨x, hx⟩ else 0

lemma rank_def {N : Net Name} (h : WF N) (ha : Acyclic N) {x : Name} (hx : x ∈ N.V) :
    rank N h ha x =
      if N.iota x = ∅ then 0
      else 1 + (members N x).attach.sup (fun y =>
        rank N h ha y.1) := by
  unfold rank
  rw [dif_pos hx, rankAux_def]
  split_ifs with h0
  · rfl
  · congr 1
    apply Finset.sup_congr rfl
    intro y hy
    have hyV : y.1 ∈ N.V := members_subset_V h y.2
    simp only [dif_pos hyV]

lemma rank_eq_zero_of_iota_empty {N : Net Name} (h : WF N) (ha : Acyclic N)
    {x : Name} (hx : x ∈ N.V) (h0 : N.iota x = ∅) : rank N h ha x = 0 := by
  rw [rank_def h ha hx, if_pos h0]

lemma rank_pos_of_iota_ne_empty {N : Net Name} (h : WF N) (ha : Acyclic N)
    {x : Name} (hx : x ∈ N.V) (h0 : N.iota x ≠ ∅) : 0 < rank N h ha x := by
  rw [rank_def h ha hx, if_neg h0]
  omega

/-- Every member has strictly smaller rank. -/
lemma rank_member_lt {N : Net Name} (h : WF N) (ha : Acyclic N)
    {x y : Name} (hx : x ∈ N.V) (hy : mem N y x) :
    rank N h ha y < rank N h ha x := by
  have hxne : N.iota x ≠ ∅ := by
    intro h0
    rcases hy with ⟨S, hS, _⟩
    rw [h0] at hS; exact Finset.notMem_empty _ hS
  have hyV : y ∈ N.V := members_subset_V h (members_of_mem hy)
  rw [rank_def h ha hx, if_neg hxne]
  let y' : {z // z ∈ members N x} := ⟨y, members_of_mem hy⟩
  have hy_in : y' ∈ (members N x).attach := Finset.mem_attach _ _
  have hle : rank N h ha y ≤ (members N x).attach.sup (fun z => rank N h ha z.1) :=
    Finset.le_sup (s := (members N x).attach) (f := fun z : {z // z ∈ members N x} => rank N h ha z.1) hy_in
  omega

end DLR

/-! ===== from Inv.lean ===== -/

/-!
# Invariants for the greedy R1 sufficiency construction

`Atomic`: for every difference edge `d` of the target `N` with endpoints
`{a,b}`, the endpoint `a` is a term of the partial copy `M` iff `d` is an
edge of `M`.  `IotaEq`: a term present in `M` has an internal in the partial
copy iff it has one in the target.  `Inv` bundles `SubNet`, `Atomic`,
`IotaEq`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

def Atomic (N M : Net Name) : Prop :=
  ∀ d ∈ N.ED, ∀ a b : Name, N.endD d = {a, b} → (a ∈ M.V ↔ d ∈ M.ED)

def IotaEq (N M : Net Name) : Prop :=
  ∀ x ∈ M.V, (N.iota x = ∅ ↔ M.iota x = ∅)

structure InvNet (N M : Net Name) : Prop where
  wf : WF M
  sub : SubNet M N
  atomic : Atomic N M
  iotaEq : IotaEq N M

lemma Atomic.other {N M : Net Name} (hAt : Atomic N M) {d : Name} (hd : d ∈ N.ED)
    {a b : Name} (hdab : N.endD d = {a, b}) : b ∈ M.V ↔ d ∈ M.ED := by
  have := hAt d hd b a (by rw [hdab, Finset.pair_comm])
  exact this

lemma endpoint_notMem_of_edge_notMem {N M : Net Name} (hAt : Atomic N M)
    {d : Name} (hd : d ∈ N.ED) (hdM : d ∉ M.ED)
    {a b : Name} (hdab : N.endD d = {a, b}) :
    a ∉ M.V ∧ b ∉ M.V := by
  constructor
  · intro h; exact hdM ((hAt d hd a b hdab).mp h)
  · intro h; exact hdM ((hAt.other hd hdab).mp h)

lemma edge_mem_of_endpoint_mem {N M : Net Name} (hAt : Atomic N M)
    {d : Name} (hd : d ∈ N.ED) {a b : Name} (hdab : N.endD d = {a, b})
    (ha : a ∈ M.V) : d ∈ M.ED :=
  (hAt d hd a b hdab).mp ha

/-! ### Preservation of `Atomic` -/

lemma atomic_addD {N M : Net Name} (h : WF N) (hmN : Matching N)
    (hAt : Atomic N M) {a b d : Name}
    (hdN : d ∈ N.ED) (hdM : d ∉ M.ED) (hdab : N.endD d = {a, b}) (hab : a ≠ b)
    (haM : a ∉ M.V) (hbM : b ∉ M.V) :
    Atomic N (addD M a b d) := by
  intro d' hd'N a' b' hd'ab
  by_cases hdd' : d' = d
  · subst hdd'
    have hpair : a' ≠ b' ∧ ({a', b'} : Finset Name) = {a, b} := by
      have hcard := h.endD_card d' hd'N
      have hne : a' ≠ b' := by
        intro h'
        rw [h'] at hd'ab
        have : ({a', a'} : Finset Name).card = 1 := by simp
        -- direct contradiction with endD card 2
        have := h.endD_card d' hd'N
        rw [hd'ab] at this
        simp at this
      exact ⟨hne, by rw [← hd'ab, hdab]⟩
    have ha' : a' = a ∨ a' = b := by
      have h1 : a' ∈ ({a, b} : Finset Name) := by rw [← hpair.2]; simp
      simpa [Finset.mem_insert, Finset.mem_singleton] using h1
    have hmem : a' ∈ (addD M a b d').V := by
      rw [addD_V]
      rcases ha' with h' | h'
      · rw [h']; exact Finset.mem_insert_self _ _
      · rw [h']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hED : d' ∈ (addD M a b d').ED := by
      rw [addD_ED]; exact Finset.mem_insert_self _ _
    exact ⟨fun _ => hED, fun _ => hmem⟩
  · have hne : d' ≠ d := hdd'
    have hnodup := endD_not_share h hmN hdN hd'N hne hdab hd'ab
    have hV : a' ∈ (addD M a b d).V ↔ a' ∈ M.V := by
      rw [addD_V, Finset.mem_insert, Finset.mem_insert]
      constructor
      · rintro (h' | h' | h')
        · exact (hnodup.1 h').elim
        · exact (hnodup.2.1 h').elim
        · exact h'
      · intro h'; exact Or.inr (Or.inr h')
    have hED : d' ∈ (addD M a b d).ED ↔ d' ∈ M.ED := by
      rw [addD_ED, Finset.mem_insert]
      constructor
      · intro h'; rcases h' with h'' | h''
        · exact absurd h'' hne
        · exact h''
      · intro h'; exact Or.inr h'
    rw [hV, hED]
    exact hAt d' hd'N a' b' hd'ab

lemma atomic_addL {N M : Net Name} (hAt : Atomic N M) {a b l : Name} :
    Atomic N (addL M a b l) := by
  intro d hd a' b' hdab
  have hV : (addL M a b l).V = M.V := rfl
  have hED : (addL M a b l).ED = M.ED := rfl
  rw [hV, hED]
  exact hAt d hd a' b' hdab

lemma atomic_addRnew {N M : Net Name} (hmN : Matching N)
    (hAt : Atomic N M) {S : Sub Name} {t : Name}
    (htN : t ∈ N.V) (htne : N.iota t ≠ ∅) :
    Atomic N (addRnew M S t) := by
  intro d hd a' b' hdab
  have ht_not : ∀ e ∈ N.ED, t ∉ N.endD e :=
    fun e he hxe => not_mem_endD_of_iota_ne_empty hmN htN htne he hxe
  have ht_not' : ∀ e ∈ N.ED, ∀ x y : Name, N.endD e = {x, y} → t ≠ x ∧ t ≠ y := by
    intro e he x y hxy
    constructor
    · intro h'; exact ht_not e he (h' ▸ (by rw [hxy]; simp))
    · intro h'; exact ht_not e he (h' ▸ (by rw [hxy]; simp))
  have hne1 := ht_not' d hd a' b' hdab
  have hV : a' ∈ (addRnew M S t).V ↔ a' ∈ M.V ∨ a' = t := by
    rw [addRnew_V, Finset.mem_insert, or_comm]
  have hED : d ∈ (addRnew M S t).ED ↔ d ∈ M.ED := by rw [addRnew_ED]
  rw [hV, hED, hAt d hd a' b' hdab]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h.symm hne1.1
  · intro h; exact Or.inl h

lemma atomic_addRreuse {N M : Net Name} (hAt : Atomic N M) {S : Sub Name} {t : Name} :
    Atomic N (addRreuse M S t) := by
  intro d hd a' b' hdab
  have hV : (addRreuse M S t).V = M.V := rfl
  have hED : (addRreuse M S t).ED = M.ED := rfl
  rw [hV, hED]
  exact hAt d hd a' b' hdab

/-! ### Preservation of `IotaEq` -/

lemma iotaEq_addD {N M : Net Name} (hI : IotaEq N M) {a b d : Name}
    (haN : a ∈ N.V) (hbN : b ∈ N.V)
    (hia : N.iota a = ∅) (hib : N.iota b = ∅) (hab : a ≠ b)
    (haM : a ∉ M.V) (hbM : b ∉ M.V) :
    IotaEq N (addD M a b d) := by
  intro x hx
  rw [addD_V, Finset.mem_insert, Finset.mem_insert] at hx
  rcases hx with h1 | h1 | hx
  · subst h1
    rw [addD_iota, Function.update_of_ne hab, Function.update_self]
    rw [hia]
  · subst h1
    rw [addD_iota, Function.update_self]
    rw [hib]
  · have hxa : x ≠ a := fun h' => haM (h' ▸ hx)
    have hxb : x ≠ b := fun h' => hbM (h' ▸ hx)
    rw [addD_iota, Function.update_of_ne hxb, Function.update_of_ne hxa]
    exact hI x hx

lemma iotaEq_addL {N M : Net Name} (hI : IotaEq N M) {a b l : Name} :
    IotaEq N (addL M a b l) := by
  intro x hx
  rw [addL_iota]
  exact hI x hx

lemma iotaEq_addRnew {N M : Net Name} (hI : IotaEq N M) {S : Sub Name} {t : Name}
    (htne : N.iota t ≠ ∅) (hSN : S ∈ N.iota t) (htM : t ∉ M.V) :
    IotaEq N (addRnew M S t) := by
  intro x hx
  rw [addRnew_V, Finset.mem_insert] at hx
  rcases hx with h1 | hx
  · subst h1
    rw [addRnew_iota, Function.update_self]
    have hneM : ({S} : Finset (Sub Name)) ≠ ∅ := by simp
    constructor
    · intro h0; exact absurd h0 htne
    · intro h0; exact absurd h0 hneM
  · have hxt : x ≠ t := fun h' => htM (h' ▸ hx)
    rw [addRnew_iota, Function.update_of_ne hxt]
    exact hI x hx

lemma iotaEq_addRreuse {N M : Net Name} (hI : IotaEq N M) {S : Sub Name} {t : Name}
    (htN : N.iota t ≠ ∅) (htM : t ∈ M.V) :
    IotaEq N (addRreuse M S t) := by
  intro x hx
  rw [addRreuse_V] at hx
  by_cases hxt : x = t
  · subst x
    have hMne : M.iota t ≠ ∅ := by
      intro h0; exact htN ((hI t hx).mpr h0)
    rw [addRreuse_iota, Function.update_self]
    constructor
    · intro h0; exact (htN h0).elim
    · intro h0
      apply (hI t hx).mpr
      have hsub : M.iota t ⊆ insert S (M.iota t) := Finset.subset_insert _ _
      exact Finset.subset_empty.mp (hsub.trans (le_of_eq h0))
  · have hi : (addRreuse M S t).iota x = M.iota x := by
      rw [addRreuse_iota, Function.update_of_ne hxt]
    rw [hi]
    exact hI x hx

end DLR

/-! ===== from Extend.lean ===== -/

/-!
# One-step progress inside the target

If `M` is a partial copy of an admissible target `N`, and `N` is not yet
complete, some legal step from `M` preserves all invariants and strictly
decreases the measure.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### `Reach` plus a last member gives a nonempty cycle -/

lemma reach1_of_reach_mem (Name : Type) [DecidableEq Name] {N : Net Name} {x y : Name}
    (hr : Reach N x y) (hm : mem N y x) : Reach1 N x x := by
  rcases reflTransGen_eq_or_transGen (Name := Name) (r := fun a b => mem N a b) hr with rfl | htr
  · exact Relation.TransGen.single hm
  · exact Relation.TransGen.trans htr (Relation.TransGen.single hm)

/-! ### (A) A missing difference edge is constructible -/

lemma Dissection_addD {N M : Net Name} (hWFN : WF N) (hmN : Matching N)
    (hWFM : WF M) (hInv : InvNet N M)
    {d : Name} (hdN : d ∈ N.ED) (hdM : d ∉ M.ED) :
    ∃ M', Step M M' ∧ WF M' ∧ InvNet N M' ∧ measure N M' < measure N M := by
  have hs : SubNet M N := hInv.sub
  have hWFM : WF M := hInv.wf
  have hAt : Atomic N M := hInv.atomic
  have hIeq : IotaEq N M := hInv.iotaEq
  obtain ⟨a, b, hab, hdab, haN, hbN, hia, hib⟩ := endD_endpoints_iota_empty hWFN hmN hdN
  have hAB : a ∉ M.V ∧ b ∉ M.V := endpoint_notMem_of_edge_notMem hAt hdN hdM hdab
  have haM : a ∉ M.V := hAB.1
  have hbM : b ∉ M.V := hAB.2
  have haf : Fresh M a := fresh_of_notMem_V hWFN hs haN haM
  have hbf : Fresh M b := fresh_of_notMem_V hWFN hs hbN hbM
  have hdV : d ∉ M.V := fun h => (Finset.disjoint_left.mp hWFN.disj_V_ED (hs.V_sub h)) hdN
  have hdf : Fresh M d := ⟨hdV, hdM, fun h => (Finset.disjoint_left.mp hWFN.disj_ED_EL hdN) (hs.EL_sub h)⟩
  have hda : d ≠ a := fun h => (Finset.disjoint_left.mp hWFN.disj_V_ED haN) (h ▸ hdN)
  have hdb : d ≠ b := fun h => (Finset.disjoint_left.mp hWFN.disj_V_ED hbN) (h ▸ hdN)
  -- legality of the step
  have hstep : Step M (addD M a b d) := by
    by_cases hV : M.V = ∅
    · exact Step.d1 M hV a b d haf hbf hdf hab hda hdb
    · have hne : M.V.Nonempty := Finset.ne_empty_iff_nonempty.mp hV
      obtain ⟨x, hx⟩ := hne
      exact Step.d M x hx a b d haf hbf hdf hab hda hdb
  -- resulting invariants
  have hSN : SubNet (addD M a b d) N := hs.addD haN hbN hdN hdM hdab hab hia hib
  have hAt' : Atomic N (addD M a b d) := atomic_addD hWFN hmN hAt hdN hdM hdab hab haM hbM
  have hIeq' : IotaEq N (addD M a b d) :=
    iotaEq_addD hIeq (a := a) (b := b) (d := d) haN hbN hia hib hab haM hbM
  have hWFM' : WF (addD M a b d) := WF_step hWFM hstep
  have hmeas : measure N (addD M a b d) < measure N M :=
    measure_addD_lt hs hdN hdM hdab hab haM hbM haN hbN hia hib
  exact ⟨addD M a b d, hstep, hWFM', ⟨hWFM', hSN, hAt', hIeq'⟩, hmeas⟩

/-! ### (B) A missing link edge with present endpoints is constructible -/

lemma Dissection_addL {N M : Net Name} (hWFN : WF N)
    (hWFM : WF M) (hInv : InvNet N M)
    {l : Name} (hlN : l ∈ N.EL) (hlM : l ∉ M.EL)
    {a b : Name} (haM : a ∈ M.V) (hbM : b ∈ M.V)
    (hend : N.endL l = ({a, b} : Multiset Name)) :
    ∃ M', Step M M' ∧ WF M' ∧ InvNet N M' ∧ measure N M' < measure N M := by
  have hs : SubNet M N := hInv.sub
  have hWFM : WF M := hInv.wf
  have hAt : Atomic N M := hInv.atomic
  have hIeq : IotaEq N M := hInv.iotaEq
  have haN : a ∈ N.V := hs.V_sub haM
  have hbN : b ∈ N.V := hs.V_sub hbM
  have hlV : l ∉ N.V := by
    intro h; exact (Finset.disjoint_left.mp hWFN.disj_V_EL h) hlN
  have hlD : l ∉ N.ED := by
    intro h; exact (Finset.disjoint_left.mp hWFN.disj_ED_EL h) hlN
  have hlf : Fresh M l := by
    refine ⟨?_, ?_, hlM⟩
    · intro h; exact hlV (hs.V_sub h)
    · intro h; exact hlD (hs.ED_sub h)
  have hstep : Step M (addL M a b l) := Step.link M a b haM hbM l hlf
  have hSN : SubNet (addL M a b l) N := hs.addL hlN hlM hend
  have hAt' : Atomic N (addL M a b l) := atomic_addL hAt
  have hIeq' : IotaEq N (addL M a b l) := iotaEq_addL hIeq
  have hWFM' : WF (addL M a b l) := WF_step hWFM hstep
  have hmeas : measure N (addL M a b l) < measure N M :=
    measure_addL_lt hs hlN hlM
  exact ⟨addL M a b l, hstep, hWFM', ⟨hWFM', hSN, hAt', hIeq'⟩, hmeas⟩

end DLR

/-! ===== from StepExist.lean ===== -/

/-!
# Existence of a progress step inside an admissible target

Given a partial copy `M` of an admissible target `N` satisfying `InvNet`,
if the measure is positive then some legal step from `M` keeps `InvNet` and
decreases the measure.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Closure guard from acyclicity of the target -/

lemma reach1_self_of_cl {N : Net Name} (ha : Acyclic N) {S : Sub Name} {t : Name}
    (hS : S ∈ N.iota t) (hcl : cl N S t) : Reach1 N t t := by
  rcases hcl with ⟨x, hxS, hr⟩
  rcases reflTransGen_eq_or_transGen (r := fun a b => mem N a b) hr with rfl | htr
  · exact Relation.TransGen.single ⟨S, hS, hxS⟩
  · exact Relation.TransGen.trans htr (Relation.TransGen.single ⟨S, hS, hxS⟩)

lemma not_cl_of_acyclic {N : Net Name} (ha : Acyclic N) {S : Sub Name} {t : Name}
    (hS : S ∈ N.iota t) : ¬ cl N S t :=
  fun h => ha t (reach1_self_of_cl ha hS h)

/-! ### Links in the target: endpoints exist and are ready -/

/-- Every link edge of a well-formed network has exactly two endpoints in `V`,
named by two elements `a, b` (possibly equal). -/
lemma endL_exists {N : Net Name} (h : WF N) {l : Name} (hl : l ∈ N.EL) :
    ∃ a b : Name, a ∈ N.V ∧ b ∈ N.V ∧ N.endL l = ({a, b} : Multiset Name) := by
  have hc : (N.endL l).card = 2 := h.endL_card l hl
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  refine ⟨a, b, ?_, ?_, hab⟩
  · exact h.endL_sub l hl a (by rw [hab]; simp)
  · exact h.endL_sub l hl b (by rw [hab]; simp)

/-- A link edge of `N` whose endpoints are already in `M.V` is a subnetwork
edge ready to be used in `M`. -/
lemma isSub_of_ready {N M : Net Name} (hWFN : WF N) (hs : SubNet M N)
    (hEDall : ∀ e ∈ N.ED, e ∈ M.ED)
    (hLinkReady : ∀ l ∈ N.EL, ∀ a b : Name, N.endL l = ({a, b} : Multiset Name) →
      a ∈ M.V → b ∈ M.V → l ∈ M.EL)
    {S : Sub Name} (hterms : S.terms ⊆ M.V) (hSN : IsSub N S) :
    IsSub M S := by
  rcases hSN with ⟨htermsN, hedgesN, hD, hL⟩
  refine ⟨hterms, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp (hedgesN he) with heD | heL
    · exact Finset.mem_union_left _ (hEDall e heD)
    · obtain ⟨a, b, haN, hbN, hlab⟩ := endL_exists hWFN heL
      have haS : a ∈ S.terms := by
        have := hL e he heL a (by rw [hlab]; simp)
        exact this
      have hbS : b ∈ S.terms := by
        have := hL e he heL b (by rw [hlab]; simp)
        exact this
      exact Finset.mem_union_right _ (hLinkReady e heL a b hlab (hterms haS) (hterms hbS))
  · intro e he heD
    have heN : e ∈ N.ED := hs.ED_sub heD
    rw [hs.endD_agree e heD]
    exact hD e he heN
  · intro e he heL
    have heN : e ∈ N.EL := hs.EL_sub heL
    rw [hs.endL_agree e heL]
    exact hL e he heN

/-! ### Choosing a term of minimal rank among missing terms -/

lemma exists_missing_min_rank {N : Net Name} (hWFN : WF N) (ha : Acyclic N)
    {M : Net Name} {W : Finset Name} (hW : W.Nonempty) (hWV : W ⊆ N.V) :
    ∃ t ∈ W, ∀ y ∈ W, rank N hWFN ha t ≤ rank N hWFN ha y :=
  Finset.exists_min_image W (fun y => rank N hWFN ha y) hW

/-! ### Case (C): add a missing term of minimal rank by `R⁺` -/

lemma step_of_missing_term {N M : Net Name} (hWFN : WF N) (hmN : Matching N)
    (hiN : InternalsHaveEdges N) (haN : Acyclic N)
    (hWFM : WF M) (hInv : InvNet N M)
    (hEDall : ∀ e ∈ N.ED, e ∈ M.ED)
    (hLinkReady : ∀ l ∈ N.EL, ∀ a b : Name, N.endL l = ({a, b} : Multiset Name) →
      a ∈ M.V → b ∈ M.V → l ∈ M.EL)
    {t : Name} (htN : t ∈ N.V) (htM : t ∉ M.V)
    (hmin : ∀ y ∈ N.V, y ∉ M.V → rank N hWFN haN t ≤ rank N hWFN haN y) :
    ∃ M', Step M M' ∧ WF M' ∧ InvNet N M' ∧ measure N M' < measure N M := by
  have hs : SubNet M N := hInv.sub
  have hAt : Atomic N M := hInv.atomic
  have hIeq : IotaEq N M := hInv.iotaEq
  have htne : N.iota t ≠ ∅ := by
    intro h0
    obtain ⟨d, hd, hxd⟩ := exists_endD_of_iota_empty hmN htN h0
    have hdM : d ∈ M.ED := hEDall d hd
    obtain ⟨a, b, hab, hdab, _, _, _, _⟩ := endD_endpoints_iota_empty hWFN hmN hd
    -- t equals a or b; in either case Atomic gives t ∈ M.V
    have ht_ab : t = a ∨ t = b := by
      have h1 : t ∈ ({a, b} : Finset Name) := by rw [← hdab]; exact hxd
      simpa [Finset.mem_insert, Finset.mem_singleton] using h1
    rcases ht_ab with h' | h'
    · have hxa : a ∈ M.V := (hAt d hd a b hdab).mpr hdM
      exact htM (h' ▸ hxa)
    · have hxb : b ∈ M.V := (Atomic.other hAt hd hdab).mpr hdM
      exact htM (h' ▸ hxb)
  obtain ⟨S, hS⟩ := Finset.ne_empty_iff_nonempty.mp htne
  have hSN : IsSub N S := hWFN.isSub t htN S hS
  have hSt : S.terms ⊆ M.V := by
    intro y hy
    have hyV : y ∈ N.V := hSN.1 hy
    by_contra hyM
    have hlt : rank N hWFN haN y < rank N hWFN haN t :=
      rank_member_lt hWFN haN htN ⟨S, hS, hy⟩
    have hle := hmin y hyV hyM
    omega
  have hSM : IsSub M S := isSub_of_ready hWFN hs hEDall hLinkReady hSt hSN
  have hne : S.edges.Nonempty := hiN t S hS
  have haf : Fresh M t :=
    ⟨htM, fun h => (Finset.disjoint_left.mp hWFN.disj_V_ED htN) (hs.ED_sub h),
      fun h => (Finset.disjoint_left.mp hWFN.disj_V_EL htN) (hs.EL_sub h)⟩
  have hstep : Step M (addRnew M S t) := Step.rNew M S t hSM hne haf
  have hSN' : SubNet (addRnew M S t) N := hs.addRnew htN hS
  have hAt' : Atomic N (addRnew M S t) := atomic_addRnew hmN hAt htN htne
  have hIeq' : IotaEq N (addRnew M S t) := iotaEq_addRnew hIeq htne hS htM
  have hWFM' : WF (addRnew M S t) := WF_step hWFM hstep
  have hmeas : measure N (addRnew M S t) < measure N M :=
    measure_addRnew_lt hWFM hs htN htM hS
  exact ⟨addRnew M S t, hstep, hWFM', ⟨hWFM', hSN', hAt', hIeq'⟩, hmeas⟩

/-! ### Case (D): add a missing internal entry by `R⁰` -/

lemma step_of_missing_internal {N M : Net Name} (hWFN : WF N) (hmN : Matching N)
    (hiN : InternalsHaveEdges N) (haN : Acyclic N)
    (hWFM : WF M) (hInv : InvNet N M)
    (hEDall : ∀ e ∈ N.ED, e ∈ M.ED)
    (hVall : ∀ x ∈ N.V, x ∈ M.V)
    (hLinkReady : ∀ l ∈ N.EL, ∀ a b : Name, N.endL l = ({a, b} : Multiset Name) →
      a ∈ M.V → b ∈ M.V → l ∈ M.EL)
    {x : Name} (hxV : x ∈ N.V) {S : Sub Name} (hSN : S ∈ N.iota x) (hSM : S ∉ M.iota x) :
    ∃ M', Step M M' ∧ WF M' ∧ InvNet N M' ∧ measure N M' < measure N M := by
  have hs : SubNet M N := hInv.sub
  have hAt : Atomic N M := hInv.atomic
  have hIeq : IotaEq N M := hInv.iotaEq
  have hxM : x ∈ M.V := hVall x hxV
  have hxNsub : IsSub N S := hWFN.isSub x hxV S hSN
  have hSMsub : IsSub M S :=
    isSub_of_ready hWFN hs hEDall hLinkReady (fun y hy => hVall y (hxNsub.1 hy)) hxNsub
  have hne : S.edges.Nonempty := hiN x S hSN
  have hxneN : N.iota x ≠ ∅ := by
    intro h0; rw [h0] at hSN; exact Finset.notMem_empty _ hSN
  have hxneM : M.iota x ≠ ∅ := by
    intro h0; exact hxneN ((hIeq x hxM).mpr h0)
  have hnotclM : ¬ cl M S x := by
    intro hcl
    exact not_cl_of_acyclic haN hSN (by
      rcases hcl with ⟨y, hyS, hr⟩
      exact ⟨y, hyS, hs.reach hr⟩)
  have hstep : Step M (addRreuse M S x) :=
    Step.rReuse M S x hSMsub hne hxM hxneM hSM hnotclM
  have hSN' : SubNet (addRreuse M S x) N := hs.addRreuse (t := x) hSN
  have hAt' : Atomic N (addRreuse M S x) := atomic_addRreuse hAt
  have hIeq' : IotaEq N (addRreuse M S x) := iotaEq_addRreuse hIeq hxneN hxM
  have hWFM' : WF (addRreuse M S x) := WF_step hWFM hstep
  have hmeas : measure N (addRreuse M S x) < measure N M :=
    measure_addRreuse_lt hWFN hs hSN hSM
  exact ⟨addRreuse M S x, hstep, hWFM', ⟨hWFM', hSN', hAt', hIeq'⟩, hmeas⟩

end DLR

/-! ===== from Progress.lean ===== -/

/-!
# Progress inside an admissible target

If `M` is an invariant partial copy of an admissible target `N` and the
measure is positive, some legal step from `M` preserves `InvNet` and
decreases the measure.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-- **Progress lemma.** -/
theorem exists_progress {N M : Net Name} (hWFN : WF N) (hmN : Matching N)
    (hiN : InternalsHaveEdges N) (haN : Acyclic N) (hInv : InvNet N M)
    (hpos : 0 < measure N M) :
    ∃ M', Step M M' ∧ InvNet N M' ∧ measure N M' < measure N M := by
  have hs : SubNet M N := hInv.sub
  have hAt : Atomic N M := hInv.atomic
  have hIeq : IotaEq N M := hInv.iotaEq
  have hWFM : WF M := hInv.wf
  by_cases hEDmiss : ∃ d ∈ N.ED, d ∉ M.ED
  · rcases hEDmiss with ⟨d, hdN, hdM⟩
    rcases Dissection_addD hWFN hmN hWFM hInv hdN hdM with ⟨M', hstep, hwf, hinv, hlt⟩
    exact ⟨M', hstep, hinv, hlt⟩
  · simp only [not_exists, not_and, not_not] at hEDmiss
    have hEDall : ∀ e ∈ N.ED, e ∈ M.ED := hEDmiss
    by_cases hlink : ∃ l ∈ N.EL, l ∉ M.EL ∧
        ∀ a b : Name, N.endL l = ({a, b} : Multiset Name) → a ∈ M.V ∧ b ∈ M.V
    · rcases hlink with ⟨l, hlN, hlM, hready⟩
      obtain ⟨a, b, haN, hbN, hlab⟩ := endL_exists hWFN hlN
      have haM : a ∈ M.V := (hready a b hlab).1
      have hbM : b ∈ M.V := (hready a b hlab).2
      rcases Dissection_addL hWFN hWFM hInv hlN hlM haM hbM hlab with ⟨M', hstep, hwf, hinv, hlt⟩
      exact ⟨M', hstep, hinv, hlt⟩
    · -- all missing link edges have at least one missing endpoint
      have hLinkReady : ∀ l ∈ N.EL, ∀ a b : Name, N.endL l = ({a, b} : Multiset Name) →
          a ∈ M.V → b ∈ M.V → l ∈ M.EL := by
        intro l hlN a b hlab haM hbM
        by_contra hlM
        apply hlink
        refine ⟨l, hlN, hlM, ?_⟩
        intro a' b' h'
        have ha' : a' = a ∨ a' = b := by
          have hm : a' ∈ ({a, b} : Multiset Name) := by
            rw [← hlab, h']; exact Multiset.mem_cons_self _ _
          simpa [Multiset.mem_cons, Multiset.mem_singleton] using hm
        have hb' : b' = a ∨ b' = b := by
          have hm : b' ∈ ({a, b} : Multiset Name) := by
            rw [← hlab, h']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
          simpa [Multiset.mem_cons, Multiset.mem_singleton] using hm
        exact ⟨ha'.elim (fun hh => hh ▸ haM) (fun hh => hh ▸ hbM),
               hb'.elim (fun hh => hh ▸ haM) (fun hh => hh ▸ hbM)⟩
      by_cases hVmiss : ∃ x ∈ N.V, x ∉ M.V
      · -- (C) missing term of minimal rank
        rcases hVmiss with ⟨x0, hx0N, hx0M⟩
        obtain ⟨t, htW, hminW⟩ := Finset.exists_min_image (N.V \ M.V)
          (fun y => rank N hWFN haN y)
          ⟨x0, Finset.mem_sdiff.mpr ⟨hx0N, hx0M⟩⟩
        have htN : t ∈ N.V := (Finset.mem_sdiff.mp htW).1
        have htM : t ∉ M.V := (Finset.mem_sdiff.mp htW).2
        have hmin : ∀ y ∈ N.V, y ∉ M.V → rank N hWFN haN t ≤ rank N hWFN haN y := by
          intro y hyN hyM
          exact hminW y (Finset.mem_sdiff.mpr ⟨hyN, hyM⟩)
        rcases step_of_missing_term hWFN hmN hiN haN hWFM hInv hEDall hLinkReady htN htM hmin with
          ⟨M', hstep, hwf, hinv, hlt⟩
        exact ⟨M', hstep, hinv, hlt⟩
      · -- all terms present; positive measure forces a missing internal
        simp only [not_exists, not_and, not_not] at hVmiss
        have hVall : ∀ x ∈ N.V, x ∈ M.V := hVmiss
        have hsumpos : 0 < ∑ x ∈ N.V, (N.iota x \ M.iota x).card := by
          have hV0 : (N.V \ M.V).card = 0 := by
            have h0 : N.V \ M.V = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro z hz
              exact (Finset.mem_sdiff.mp hz).2 (hVall z (Finset.mem_sdiff.mp hz).1)
            rw [h0]; simp
          have hED0 : (N.ED \ M.ED).card = 0 := by
            have h0 : N.ED \ M.ED = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro z hz
              exact (Finset.mem_sdiff.mp hz).2 (hEDall z (Finset.mem_sdiff.mp hz).1)
            rw [h0]; simp
          have hEL0 : (N.EL \ M.EL).card = 0 := by
            have h0 : N.EL \ M.EL = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro z hz
              rcases Finset.mem_sdiff.mp hz with ⟨hzN, hzM⟩
              obtain ⟨a, b, haN, hbN, hlab⟩ := endL_exists hWFN hzN
              by_cases hm : a ∈ M.V ∧ b ∈ M.V
              · exact hzM (hLinkReady z hzN a b hlab hm.1 hm.2)
              · rcases Classical.em (a ∈ M.V) with ha | ha
                · have hb : b ∉ M.V := fun hb => hm ⟨ha, hb⟩
                  exact hb (hVall b hbN)
                · exact ha (hVall a haN)
            rw [h0]; simp
          unfold measure at hpos
          omega
        have hne_sum : (∑ x ∈ N.V, (N.iota x \ M.iota x).card) ≠ 0 := by omega
        obtain ⟨x, hxN, hxpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
        have hnonempty : (N.iota x \ M.iota x).Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨S, hSdiff⟩ := hnonempty
        rcases Finset.mem_sdiff.mp hSdiff with ⟨hSN, hSM⟩
        rcases step_of_missing_internal hWFN hmN hiN haN hWFM hInv hEDall hVall hLinkReady hxN hSN hSM with
          ⟨M', hstep, hwf, hinv, hlt⟩
        exact ⟨M', hstep, hinv, hlt⟩

end DLR

/-! ===== from Main.lean ===== -/

/-!
# R1: exact generation

For a finite network `N`, `N` is reachable from the empty network by legal
steps iff (a) `Matching N`, (b) `InternalsHaveEdges N`, (c) `Acyclic N`
(together with `WF N`, which is part of the typing of networks here).
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### The empty network is an invariant partial copy of everything -/

lemma emptyNet_subNet (N : Net Name) : SubNet (emptyNet Name) N where
  V_sub := Finset.empty_subset _
  ED_sub := Finset.empty_subset _
  EL_sub := Finset.empty_subset _
  endD_agree := by intro e he; simp [emptyNet] at he
  endL_agree := by intro e he; simp [emptyNet] at he
  iota_sub := by intro x; simp [emptyNet]

lemma emptyNet_atomic (N : Net Name) : Atomic N (emptyNet Name) := by
  intro d hd a b hdab
  simp [emptyNet]

lemma emptyNet_iotaEq (N : Net Name) : IotaEq N (emptyNet Name) := by
  intro x hx
  simp [emptyNet] at hx

lemma emptyNet_invNet (N : Net Name) : InvNet N (emptyNet Name) :=
  ⟨emptyNet_WF Name, emptyNet_subNet N, emptyNet_atomic N, emptyNet_iotaEq N⟩

/-- If a network has measure zero, it is the target. -/
lemma eq_of_measure_zero {N M : Net Name} (hN : WF N) (hM : WF M)
    (hs : SubNet M N) (h0 : measure N M = 0) : M = N := by
  obtain ⟨hV, hED, hEL, hi⟩ := (measure_eq_zero_iff hN hM hs).mp h0
  cases M with
  | mk V ED EL endD endL iota =>
    cases N with
    | mk V' ED' EL' endD' endL' iota' =>
      simp only at hV hED hEL hi
      subst hV; subst hED; subst hEL
      have hfun : iota = iota' := funext hi
      have hendD : endD = endD' := by
        funext e
        by_cases he : e ∈ ED
        · exact hs.endD_agree e he
        · exact (hM.endD_empty e he).trans (hN.endD_empty e he).symm
      have hendL : endL = endL' := by
        funext e
        by_cases he : e ∈ EL
        · exact hs.endL_agree e he
        · exact (hM.endL_zero e he).trans (hN.endL_zero e he).symm
      subst hfun; subst hendD; subst hendL
      rfl

/-- A state with positive measure has at least one more legal step. -/
theorem exists_step_of_pos {N M : Net Name} (hN : WF N) (hmN : Matching N)
    (hiN : InternalsHaveEdges N) (haN : Acyclic N) (hInv : InvNet N M)
    (hpos : 0 < measure N M) :
    ∃ M', Step M M' ∧ InvNet N M' ∧ measure N M' < measure N M :=
  exists_progress hN hmN hiN haN hInv hpos

/-- **R1 sufficiency by strong induction on the measure.**  From any invariant
partial copy of an admissible target, the target is reachable by legal steps. -/
theorem reachable_of_inv {N M : Net Name} (hN : WF N) (hmN : Matching N)
    (hiN : InternalsHaveEdges N) (haN : Acyclic N) (hInv : InvNet N M) :
    Relation.ReflTransGen Step M N := by
  let P : Nat → Prop := fun k => ∀ (M : Net Name), InvNet N M → measure N M = k →
    Relation.ReflTransGen Step M N
  have hP : ∀ k, P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro M hInv hk
        by_cases h0 : measure N M = 0
        · have heq : M = N := eq_of_measure_zero hN hInv.wf hInv.sub h0
          subst heq
          exact Relation.ReflTransGen.refl
        · have hpos : 0 < measure N M := by omega
          obtain ⟨M', hstep, hInv', hlt⟩ :=
            exists_step_of_pos hN hmN hiN haN hInv hpos
          have hlt' : measure N M' < k := by omega
          have hrec : Relation.ReflTransGen Step M' N :=
            ih (measure N M') hlt' M' hInv' rfl
          exact Relation.ReflTransGen.head hstep hrec
  exact hP (measure N M) M hInv rfl

/-- **R1: exact generation.**  The admissible networks are exactly the networks
reachable from the empty network by legal steps. -/
theorem constructible_iff {N : Net Name} (hN : WF N) :
    (Matching N ∧ InternalsHaveEdges N ∧ Acyclic N) ↔ Reachable N := by
  constructor
  · rintro ⟨hm, hi, ha⟩
    exact reachable_of_inv hN hm hi ha (emptyNet_invNet N)
  · intro hr
    rcases reachable_conditions hr with ⟨_, hm, hi, ha⟩
    exact ⟨hm, hi, ha⟩

end DLR
