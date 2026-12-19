import DLR.R1

/-! ===== from Deriv.lean ===== -/

/-!
# Derivations with length and the energy invariant

`Deriv M N k`: a legal sequence of `k` steps from `M` to `N`.
`energy N = |ED| + |EL| + Σ_x |iota x|` increases by exactly one at every
step, so every derivation from the empty network to `N` has length
`energy N`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! `Deriv` and `energy` are defined in `Spec.lean`. -/

lemma Deriv.reachable {M N : Net Name} {k : Nat} (h : Deriv Name M N k) :
    Relation.ReflTransGen Step M N := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step hs _ ih => exact Relation.ReflTransGen.head hs ih

/-- Appending one step at the end of a derivation. -/
lemma Deriv.append {A B C : Net Name} {k : Nat} (h : Deriv Name A B k) (hs : Step B C) :
    Deriv Name A C (k + 1) := by
  induction h with
  | refl => exact Deriv.step hs (Deriv.refl C)
  | step hs' _ ih => exact Deriv.step hs' (ih hs)

lemma reachable_deriv {M N : Net Name} (h : Relation.ReflTransGen Step M N) :
    ∃ k, Deriv Name M N k := by
  induction h with
  | refl => exact ⟨0, Deriv.refl _⟩
  | tail _ hs ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, hk.append hs⟩

/-! ### Energy increases by exactly one per step -/

lemma energy_emptyNet (Name : Type) [DecidableEq Name] : energy (emptyNet Name) = 0 := by
  simp [energy, emptyNet]

lemma energy_addD {N : Net Name} {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
    (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    energy (addD N a b d) = energy N + 1 := by
  have hVa : a ∉ N.V := ha.1
  have hVb : b ∉ N.V := hb.1
  have hVd : d ∉ N.V := hd.1
  have hEa : a ∉ N.ED := ha.2.1
  have hEb : b ∉ N.ED := hb.2.1
  have hEd : d ∉ N.ED := hd.2.1
  have hLa : a ∉ N.EL := ha.2.2
  have hLb : b ∉ N.EL := hb.2.2
  have hLd : d ∉ N.EL := hd.2.2
  unfold energy
  rw [addD_ED, addD_EL, addD_V, addD_iota]
  have hcard_ED : (insert d N.ED).card = N.ED.card + 1 :=
    Finset.card_insert_of_notMem hEd
  -- sum over insert a (insert b N.V)
  have ha_notin : a ∉ insert b N.V := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hab, hVa⟩
  have hsum : (∑ x ∈ insert a (insert b N.V),
      (Function.update (Function.update N.iota a ∅) b ∅ x).card)
      = ∑ x ∈ N.V, (N.iota x).card := by
    rw [Finset.sum_insert ha_notin, Finset.sum_insert hVb]
    have h1 : (Function.update (Function.update N.iota a ∅) b ∅ a).card = 0 := by
      rw [Function.update_of_ne hab, Function.update_self]; simp
    have h2 : (Function.update (Function.update N.iota a ∅) b ∅ b).card = 0 := by
      rw [Function.update_self]; simp
    rw [h1, h2, zero_add, zero_add]
    apply Finset.sum_congr rfl
    intro x hx
    have hxa : x ≠ a := fun h' => hVa (h' ▸ hx)
    have hxb : x ≠ b := fun h' => hVb (h' ▸ hx)
    rw [Function.update_of_ne hxb, Function.update_of_ne hxa]
  rw [hcard_ED, hsum]
  omega

lemma energy_addL {N : Net Name} {a b l : Name} (hl : Fresh N l) :
    energy (addL N a b l) = energy N + 1 := by
  unfold energy
  rw [addL_ED, addL_EL, addL_V, addL_iota]
  rw [Finset.card_insert_of_notMem hl.2.2]
  omega

lemma energy_addRnew {N : Net Name} {S : Sub Name} {t : Name} (ht : Fresh N t) :
    energy (addRnew N S t) = energy N + 1 := by
  unfold energy
  rw [addRnew_ED, addRnew_EL, addRnew_V, addRnew_iota]
  rw [Finset.sum_insert ht.1]
  have hself : (Function.update N.iota t {S} t).card = 1 := by
    rw [Function.update_self]; simp
  have hrest : ∑ x ∈ N.V, (Function.update N.iota t {S} x).card
      = ∑ x ∈ N.V, (N.iota x).card := by
    apply Finset.sum_congr rfl
    intro x hx
    have hxt : x ≠ t := fun h' => ht.1 (h' ▸ hx)
    rw [Function.update_of_ne hxt]
  rw [hself, hrest]
  omega

lemma energy_addRreuse {N : Net Name} {S : Sub Name} {t : Name} (htV : t ∈ N.V)
    (hn : S ∉ N.iota t) :
    energy (addRreuse N S t) = energy N + 1 := by
  unfold energy
  rw [addRreuse_ED, addRreuse_EL, addRreuse_V, addRreuse_iota]
  have hL : (∑ x ∈ N.V, (Function.update N.iota t (insert S (N.iota t)) x).card)
      = (∑ x ∈ N.V, (N.iota x).card) + 1 := by
    rw [← Finset.sum_erase_add N.V (fun x => (Function.update N.iota t (insert S (N.iota t)) x).card) htV]
    rw [Function.update_self]
    have hcard : (insert S (N.iota t)).card = (N.iota t).card + 1 :=
      Finset.card_insert_of_notMem hn
    have hsum_eq : (∑ x ∈ N.V.erase t, (Function.update N.iota t (insert S (N.iota t)) x).card)
        = ∑ x ∈ N.V.erase t, (N.iota x).card := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxt : x ≠ t := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hxt]
    have hrec := Finset.sum_erase_add N.V (fun x => (N.iota x).card) htV
    rw [hsum_eq, hcard]
    omega
  rw [hL]
  omega

lemma energy_step {M N : Net Name} (h : Step M N) : energy N = energy M + 1 := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb =>
      exact energy_addD ha hb hd hab hda hdb
  | d x hx a b d ha hb hd hab hda hdb =>
      exact energy_addD ha hb hd hab hda hdb
  | link a b ha hb l hl => exact energy_addL hl
  | rNew S t hS hne ht => exact energy_addRnew ht
  | rReuse S t hS hne tV tne hnotin hcl => exact energy_addRreuse tV hnotin

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-- Energy of a derivation endpoint: `energy N` is exactly the number of steps
in any derivation from the empty network to `N`. -/
lemma deriv_length_eq_energy {M N : Net Name} {k : Nat} (h : Deriv Name M N k) :
    energy N = energy M + k := by
  induction h with
  | refl => simp
  | step hs _ ih =>
      rw [ih, energy_step hs]
      omega

lemma deriv_from_empty_length {N : Net Name} {k : Nat} (h : Deriv Name (emptyNet Name) N k) :
    k = energy N := by
  have := deriv_length_eq_energy h
  rw [energy_emptyNet] at this
  omega

/-- Every derivation from the empty network to `N` has the same length `energy N`. -/
lemma constructible_deriv_length {N : Net Name} (hr : Reachable N) :
    ∃ h : Deriv Name (emptyNet Name) N (energy N), True := by
  unfold Reachable at hr
  rcases reachable_deriv hr with ⟨k, hk⟩
  have hkE : k = energy N := deriv_from_empty_length hk
  exact ⟨hkE ▸ hk, trivial⟩

end DLR

/-! ===== from Embed.lean ===== -/

/-!
# Embeddings

An embedding `X ↪ N` is an injective renaming of names that preserves edge
kinds and endpoints and sends each internal subnetwork of `X` to an internal
subnetwork of the image term in `N`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! `mapSub`, `Emb`, `Embeds` are defined in `Spec.lean`. -/

@[simp] lemma mapSub_terms (f : Name → Name) (S : Sub Name) :
    (mapSub f S).terms = S.terms.image f := rfl
@[simp] lemma mapSub_edges (f : Name → Name) (S : Sub Name) :
    (mapSub f S).edges = S.edges.image f := rfl


namespace Emb
variable {f : Name → Name} {X N : Net Name}

lemma mem_of_mem (h : Emb f X N) (hX : WF X) {y x : Name} (hm : mem X y x) :
    mem N (f y) (f x) := by
  rcases hm with ⟨S, hS, hy⟩
  have hxV : x ∈ X.V := by
    by_cases hx : x ∈ X.V
    · exact hx
    · rw [hX.iota_empty x hx] at hS
      exact absurd hS (Finset.notMem_empty _)
  refine ⟨mapSub f S, ?_, ?_⟩
  · exact h.iota_img x hxV S hS
  · simp only [mapSub_terms, Finset.mem_image]
    exact ⟨y, hy, rfl⟩

lemma reach_of_reach (h : Emb f X N) (hX : WF X) {y x : Name} (hr : Reach X y x) :
    Reach N (f y) (f x) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (h.mem_of_mem hX hm)

lemma reach1_of_reach1 (h : Emb f X N) (hX : WF X) {y x : Name} (hr : Reach1 X y x) :
    Reach1 N (f y) (f x) := by
  induction hr with
  | single hm => exact Relation.TransGen.single (h.mem_of_mem hX hm)
  | tail _ hm ih => exact Relation.TransGen.tail ih (h.mem_of_mem hX hm)

end Emb

namespace Emb

variable {Name : Type} [DecidableEq Name]

lemma id_emb (X : Net Name) : Emb id X X where
  inj := fun _ _ h => h
  V_mem := fun x hx => hx
  ED_mem := fun e he => he
  EL_mem := fun e he => he
  endD_img := by intro e he; simp
  endL_img := by intro e he; simp
  iota_img := by
    intro x hx S hS
    have hmap : mapSub id S = S := by
      cases S with
      | mk t er => simp [mapSub]
    rw [hmap]
    exact hS

lemma comp {f g : Name → Name} {X Y Z : Net Name} (hf : Emb f X Y) (hg : Emb g Y Z) :
    Emb (g ∘ f) X Z where
  inj := fun a b h => hf.inj (hg.inj h)
  V_mem := fun x hx => hg.V_mem (f x) (hf.V_mem x hx)
  ED_mem := fun e he => hg.ED_mem (f e) (hf.ED_mem e he)
  EL_mem := fun e he => hg.EL_mem (f e) (hf.EL_mem e he)
  endD_img := by
    intro e he
    have h1 : (X.endD e).image f = Y.endD (f e) := hf.endD_img e he
    have h2 : (Y.endD (f e)).image g = Z.endD (g (f e)) := hg.endD_img (f e) (hf.ED_mem e he)
    have h3 : (X.endD e).image (g ∘ f) = (Y.endD (f e)).image g := by
      rw [← h1, Finset.image_image]
    rw [h3, h2]
    rfl
  endL_img := by
    intro e he
    have h1 : (X.endL e).map f = Y.endL (f e) := hf.endL_img e he
    have h2 : (Y.endL (f e)).map g = Z.endL (g (f e)) := hg.endL_img (f e) (hf.EL_mem e he)
    have h3 : (X.endL e).map (g ∘ f) = (Y.endL (f e)).map g := by
      rw [← h1, Multiset.map_map]
    rw [h3, h2]
    rfl
  iota_img := by
    intro x hx S hS
    have h1 := hf.iota_img x hx S hS
    have h2 := hg.iota_img (f x) (hf.V_mem x hx) (mapSub f S) h1
    have hcomp : mapSub (g ∘ f) S = mapSub g (mapSub f S) := by
      cases S with
      | mk t er => simp only [mapSub, Finset.image_image]
    rw [hcomp]
    exact h2

lemma trans {X Y Z : Net Name} (h1 : Embeds X Y) (h2 : Embeds Y Z) : Embeds X Z := by
  rcases h1 with ⟨f, hf⟩
  rcases h2 with ⟨g, hg⟩
  exact ⟨g ∘ f, hf.comp hg⟩

end Emb

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! `Embeddable` is defined in `Spec.lean`. -/

end DLR

/-! ===== from Fresh.lean ===== -/

/-!
# Choosing fresh names from an infinite supply
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma exists_fresh_finset [Infinite Name] (F : Finset Name) (n : Nat) :
    ∃ T : Finset Name, T.card = n ∧ Disjoint T F := by
  induction n with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
      rcases ih with ⟨T, hTcard, hTdisj⟩
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ T)
      refine ⟨insert x T, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem]
        · omega
        · intro hmem
          exact hx (Finset.mem_union_right F hmem)
      · rw [Finset.disjoint_left]
        intro y hy hF
        rcases Finset.mem_insert.mp hy with rfl | hyT
        · exact hx (Finset.mem_union_left T hF)
        · exact (Finset.disjoint_left.mp hTdisj hyT) hF

end DLR

/-! ===== from Stage.lean ===== -/

/-!
# Structure of an embeddable set

For a network `X` embedded into a constructible network, the inherited
conditions are weaker than R1's: difference edges form a matching on terms
with empty internals, two distinct edges share no endpoint, internals still
contain edges, and membership is acyclic.  Terms with empty internals need not
be matched yet.  `Stage X` records these inherited properties and `unmatched X`
is the set of terms R3 has to pair up.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma mem_zeroIota {X : Net Name} {x : Name} :
    x ∈ zeroIota X ↔ x ∈ X.V ∧ X.iota x = ∅ := by
  unfold zeroIota
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, of_decide_eq_true h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, decide_eq_true h'⟩

lemma mem_ends {X : Net Name} {x : Name} :
    x ∈ ends X ↔ ∃ d ∈ X.ED, x ∈ X.endD d := by
  unfold ends
  rw [Finset.mem_biUnion]

lemma mem_unmatched {X : Net Name} {x : Name} :
    x ∈ unmatched X ↔ x ∈ zeroIota X ∧ x ∉ ends X := by
  unfold unmatched
  rw [Finset.mem_sdiff]

/-! `zeroIota`, `ends`, `unmatched`, `Stage` are defined in `Spec.lean`. -/

/-! ### Basic consequences for `Stage` -/

lemma Stage.ends_zero {X : Net Name} (hs : Stage X) {x : Name} (hx : x ∈ ends X) :
    x ∈ X.V ∧ X.iota x = ∅ := by
  rw [mem_ends] at hx
  rcases hx with ⟨d, hd, hxd⟩
  exact ⟨hs.wf.endD_sub d hd hxd, hs.endpoints_zero d hd x hxd⟩

lemma Stage.unmatched_zero {X : Net Name} (hs : Stage X) {x : Name}
    (hx : x ∈ unmatched X) : x ∈ X.V ∧ X.iota x = ∅ :=
  mem_zeroIota.mp ((mem_unmatched.mp hx).1)

lemma Stage.not_endpoint_of_unmatched {X : Net Name} (hs : Stage X) {x : Name}
    (hx : x ∈ unmatched X) : x ∉ ends X := (mem_unmatched.mp hx).2

lemma Stage.degree_zero_of_pos {X : Net Name} (hs : Stage X) {x : Name}
    (hxV : x ∈ X.V) (hne : X.iota x ≠ ∅) : diffDegree X x = 0 := by
  unfold diffDegree
  have hempty : X.ED.filter (fun e => decide (x ∈ X.endD e)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    have hxnot : x ∉ X.endD e := fun hxd => hne (hs.endpoints_zero e he x hxd)
    simpa using hxnot
  rw [hempty]; rfl

lemma Stage.degree_one_of_endpoint {X : Net Name} (hs : Stage X) {x d : Name}
    (hd : d ∈ X.ED) (hxd : x ∈ X.endD d) : diffDegree X x = 1 := by
  unfold diffDegree
  have hset : X.ED.filter (fun e => decide (x ∈ X.endD e)) = {d} := by
    ext e
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hxe⟩
      by_contra hne
      exact hs.match_disj d hd e he (fun h => hne h.symm) x hxd (of_decide_eq_true hxe)
    · intro h; subst h
      exact ⟨hd, decide_eq_true hxd⟩
  rw [hset]; simp

lemma Stage.matching_of_unmatched_empty {X : Net Name} (hs : Stage X)
    (h0 : unmatched X = ∅) : Matching X := by
  intro x hxV
  by_cases hi : X.iota x = ∅
  · left
    constructor
    · exact hi
    · have hmem0 : x ∈ zeroIota X := mem_zeroIota.mpr ⟨hxV, hi⟩
      have hnun : x ∉ unmatched X := by rw [h0]; simp
      rw [mem_unmatched] at hnun
      have hend : x ∈ ends X := by
        by_contra hxend
        exact hnun ⟨hmem0, hxend⟩
      rw [mem_ends] at hend
      rcases hend with ⟨d, hd, hxd⟩
      exact hs.degree_one_of_endpoint hd hxd
  · right
    constructor
    · exact hi
    · exact hs.degree_zero_of_pos hxV hi

lemma Stage.unmatched_subset_zero {X : Net Name} : unmatched X ⊆ zeroIota X :=
  fun _ h => (mem_unmatched.mp h).1

/-! ### Inheritance from an embedding into an admissible host -/

lemma Emb.endpoint_of_zero {X N : Net Name} {f : Name → Name}
    (hX : WF X) (hN : WF N) (hmN : Matching N) (hf : Emb f X N)
    {d : Name} (hd : d ∈ X.ED) {x : Name} (hxd : x ∈ X.endD d) :
    N.iota (f x) = ∅ := by
  have hdN : f d ∈ N.ED := hf.ED_mem d hd
  have himg : N.endD (f d) = (X.endD d).image f := (hf.endD_img d hd).symm
  have hfxN : f x ∈ N.endD (f d) := by
    rw [himg]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩
  have hfxV : f x ∈ N.V := hN.endD_sub (f d) hdN hfxN
  have hpos : 0 < diffDegree N (f x) := diffDegree_pos_of_mem hdN hfxN
  by_contra hne
  rcases hmN (f x) hfxV with h | h
  · exact hne h.1
  · rw [h.2] at hpos
    exact Nat.lt_irrefl 0 hpos

lemma Emb.stage {X N : Net Name} {f : Name → Name} (hX : WF X)
    (hN : WF N) (hmN : Matching N) (hiN : InternalsHaveEdges N)
    (haN : Acyclic N) (hf : Emb f X N) : Stage X where
  wf := hX
  endpoints_zero := by
    intro d hd x hxd
    by_contra hne
    obtain ⟨S, hS⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hxV : x ∈ X.V := by
      by_contra hxV
      rw [hX.iota_empty x hxV] at hS
      exact Finset.notMem_empty _ hS
    have hNz : N.iota (f x) = ∅ := hf.endpoint_of_zero hX hN hmN hd hxd
    have himgS : mapSub f S ∈ N.iota (f x) := hf.iota_img x hxV S hS
    rw [hNz] at himgS
    exact Finset.notMem_empty _ himgS
  match_disj := by
    intro d hd d' hd' hne x hxd hxd'
    have hdN : f d ∈ N.ED := hf.ED_mem d hd
    have hdN' : f d' ∈ N.ED := hf.ED_mem d' hd'
    have hnef : f d ≠ f d' := fun h' => hne (hf.inj h')
    have himg : N.endD (f d) = (X.endD d).image f := (hf.endD_img d hd).symm
    have himg' : N.endD (f d') = (X.endD d').image f := (hf.endD_img d' hd').symm
    have hx1 : f x ∈ N.endD (f d) := by
      rw [himg]; exact Finset.mem_image.mpr ⟨x, hxd, rfl⟩
    have hx2 : f x ∈ N.endD (f d') := by
      rw [himg']; exact Finset.mem_image.mpr ⟨x, hxd', rfl⟩
    obtain ⟨a, b, hab, hdab⟩ := Finset.card_eq_two.mp (hN.endD_card (f d) hdN)
    obtain ⟨a', b', hab', hda'b'⟩ := Finset.card_eq_two.mp (hN.endD_card (f d') hdN')
    have hnodup := endD_not_share hN hmN (d := f d) (d' := f d') hdN hdN' hnef.symm hdab hda'b'
    rw [hdab] at hx1
    rw [hda'b'] at hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hnodup.1 (h2.symm.trans h1)
    · exact hnodup.2.2.1 (h2.symm.trans h1)
    · exact hnodup.2.1 (h2.symm.trans h1)
    · exact hnodup.2.2.2 (h2.symm.trans h1)
  ihe := by
    intro x S hS
    have hxV : x ∈ X.V := by
      by_contra hxV
      rw [hX.iota_empty x hxV] at hS
      exact Finset.notMem_empty _ hS
    have hmap : mapSub f S ∈ N.iota (f x) := hf.iota_img x hxV S hS
    have hne : (mapSub f S).edges.Nonempty := hiN (f x) (mapSub f S) hmap
    obtain ⟨e, he⟩ := hne
    simp only [mapSub_edges, Finset.mem_image] at he
    rcases he with ⟨e0, he0, _⟩
    exact ⟨e0, he0⟩
  acyclic := by
    intro x hx
    exact haN (f x) (hf.reach1_of_reach1 hX hx)

end DLR

/-! ===== from Host.lean ===== -/

/-!
# R3: extending an embeddable target into a constructible host

Two elementary operations extend `X` without touching its internals or its
existing edges:

* `addEdge X d u v`: add a fresh difference edge `d` between two existing
  unmatched terms `u, v`;
* `addFreshPair X u a d`: add a fresh term `a` with empty internals and a
  fresh difference edge `d` between the unmatched term `u` and `a`.

Both preserve `Stage` and strictly shrink the set of unmatched terms.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-- Add a fresh difference edge `d` between existing terms `u` and `v`. -/
def addEdge (N : Net Name) (d u v : Name) : Net Name :=
  { N with ED := insert d N.ED, endD := Function.update N.endD d {u, v} }

@[simp] lemma addEdge_V (N : Net Name) (d u v : Name) : (addEdge N d u v).V = N.V := rfl
@[simp] lemma addEdge_ED (N : Net Name) (d u v : Name) :
    (addEdge N d u v).ED = insert d N.ED := rfl
@[simp] lemma addEdge_EL (N : Net Name) (d u v : Name) : (addEdge N d u v).EL = N.EL := rfl
@[simp] lemma addEdge_endD (N : Net Name) (d u v : Name) :
    (addEdge N d u v).endD = Function.update N.endD d {u, v} := rfl
@[simp] lemma addEdge_endL (N : Net Name) (d u v : Name) :
    (addEdge N d u v).endL = N.endL := rfl
@[simp] lemma addEdge_iota (N : Net Name) (d u v : Name) :
    (addEdge N d u v).iota = N.iota := rfl

/-- Add a fresh term `a` (empty internals) and a fresh difference edge `d`
between the existing term `u` and `a`. -/
def addFreshPair (N : Net Name) (u a d : Name) : Net Name :=
  { N with
    V := insert a N.V
    ED := insert d N.ED
    endD := Function.update N.endD d {u, a} }

@[simp] lemma addFreshPair_V (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).V = insert a N.V := rfl
@[simp] lemma addFreshPair_ED (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).ED = insert d N.ED := rfl
@[simp] lemma addFreshPair_EL (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).EL = N.EL := rfl
@[simp] lemma addFreshPair_endD (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).endD = Function.update N.endD d {u, a} := rfl
@[simp] lemma addFreshPair_endL (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).endL = N.endL := rfl
@[simp] lemma addFreshPair_iota (N : Net Name) (u a d : Name) :
    (addFreshPair N u a d).iota = N.iota := rfl

/-! ### `Stage` preservation for `addEdge` -/

lemma ends_addEdge {X : Net Name} {d : Name} {u v : Name}
    (hd : d ∉ X.ED) :
    ends (addEdge X d u v) = insert u (insert v (ends X)) := by
  ext x
  simp only [ends, addEdge_ED, addEdge_endD, Finset.mem_biUnion, Finset.mem_insert]
  constructor
  · rintro ⟨e, he | he, hxe⟩
    · -- e = d
      subst he
      rw [Function.update_self] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
      rcases hxe with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hne : e ≠ d := fun h' => hd (h' ▸ he)
      rw [Function.update_of_ne hne] at hxe
      exact Or.inr (Or.inr ⟨e, he, hxe⟩)
  · rintro (rfl | rfl | ⟨e, he, hxe⟩)
    · exact ⟨d, Or.inl rfl, by rw [Function.update_self]; simp⟩
    · exact ⟨d, Or.inl rfl, by rw [Function.update_self]; simp⟩
    · refine ⟨e, Or.inr he, ?_⟩
      have hne : e ≠ d := fun h' => hd (h' ▸ he)
      rw [Function.update_of_ne hne]
      exact hxe

lemma stage_addEdge {X : Net Name} (hX : Stage X) {d u v : Name}
    (hu : u ∈ unmatched X) (hv : v ∈ unmatched X) (huv : u ≠ v)
    (hd : Fresh X d) : Stage (addEdge X d u v) := by
  have hduV : d ∉ X.V := hd.1
  have hdED : d ∉ X.ED := hd.2.1
  have hdEL : d ∉ X.EL := hd.2.2
  have huV : u ∈ X.V := (hX.unmatched_zero hu).1
  have hvV : v ∈ X.V := (hX.unmatched_zero hv).1
  have hui : X.iota u = ∅ := (hX.unmatched_zero hu).2
  have hvi : X.iota v = ∅ := (hX.unmatched_zero hv).2
  have hu_notends : u ∉ ends X := hX.not_endpoint_of_unmatched hu
  have hv_notends : v ∉ ends X := hX.not_endpoint_of_unmatched hv
  constructor
  · -- WF
    have hWF := hX.wf
    constructor
    · -- disjoint V ED
      rw [Finset.disjoint_left]
      intro x hxV hxE
      rw [addEdge_V] at hxV
      rw [addEdge_ED, Finset.mem_insert] at hxE
      rcases hxE with rfl | hxE
      · exact hduV hxV
      · exact (Finset.disjoint_left.mp hWF.disj_V_ED hxV) hxE
    · rw [addEdge_V, addEdge_EL]; exact hWF.disj_V_EL
    · rw [addEdge_ED, addEdge_EL, Finset.disjoint_left]
      intro x hxE hxL
      rw [Finset.mem_insert] at hxE
      rcases hxE with rfl | hxE
      · exact hdEL hxL
      · exact (Finset.disjoint_left.mp hWF.disj_ED_EL hxE) hxL
    · intro e he
      rw [addEdge_ED, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [addEdge_endD, Function.update_self]
        simp [huv]
      · have hne : e ≠ d := fun h' => hdED (h' ▸ he)
        rw [addEdge_endD, Function.update_of_ne hne]
        exact hWF.endD_card e he
    · intro e he
      rw [addEdge_ED, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [addEdge_endD, Function.update_self]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · have hne : e ≠ d := fun h' => hdED (h' ▸ he)
        rw [addEdge_endD, Function.update_of_ne hne]
        exact hWF.endD_sub e he
    · intro e he; rw [addEdge_EL] at he; exact hWF.endL_card e he
    · intro e he; rw [addEdge_EL] at he; exact hWF.endL_sub e he
    · -- isSub
      intro x hxV S hS
      rw [addEdge_V] at hxV
      have h0 := hWF.isSub x hxV S hS
      rcases h0 with ⟨ht, he, hD, hL⟩
      refine ⟨ht, ?_, ?_, ?_⟩
      · intro e he2
        rcases Finset.mem_union.mp (he he2) with hED | hEL
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hED)
        · exact Finset.mem_union_right _ hEL
      · intro e he2 heY
        rw [addEdge_ED, Finset.mem_insert] at heY
        rcases heY with rfl | heY
        · -- e = d: contradiction, d not in S.edges (S.edges ⊆ X.ED ∪ X.EL)
          rcases Finset.mem_union.mp (he he2) with hED | hEL
          · exact absurd hED hdED
          · exact absurd hEL hdEL
        · rw [addEdge_endD]
          have hne : e ≠ d := fun h' => hdED (h' ▸ heY)
          rw [Function.update_of_ne hne]
          exact hD e he2 heY
      · intro e he2 heL
        exact hL e he2 heL
    · -- iota_empty
      intro x hx
      rw [addEdge_V] at hx
      rw [addEdge_iota]
      exact hWF.iota_empty x hx
    · -- endD_empty
      intro e he
      rw [addEdge_ED, Finset.mem_insert, not_or] at he
      rcases he with ⟨hed, heED⟩
      rw [addEdge_endD, Function.update_of_ne hed]
      exact hWF.endD_empty e heED
    · intro e he
      rw [addEdge_EL] at he
      exact hWF.endL_zero e he
  · -- endpoints_zero
    intro e he x hxe
    rw [addEdge_ED, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [addEdge_endD, Function.update_self] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rcases hxe with rfl | rfl
      · exact hui
      · exact hvi
    · have hne : e ≠ d := fun h' => hdED (h' ▸ he)
      rw [addEdge_endD, Function.update_of_ne hne] at hxe
      exact hX.endpoints_zero e he x hxe
  · -- match_disj
    intro d1 hd1 d2 hd2 hne x hx1 hx2
    rw [addEdge_ED] at hd1 hd2
    rcases Finset.mem_insert.mp hd1 with h1eq | hd1'
    · subst d1
      rcases Finset.mem_insert.mp hd2 with h2eq | hd2'
      · exact hne h2eq.symm
      · rw [addEdge_endD, Function.update_self] at hx1
        have h2ne : d2 ≠ d := by intro h'; rw [h'] at hd2'; exact hdED hd2'
        rw [addEdge_endD, Function.update_of_ne h2ne] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl
        · exact hu_notends (mem_ends.mpr ⟨d2, hd2', hx2⟩)
        · exact hv_notends (mem_ends.mpr ⟨d2, hd2', hx2⟩)
    · rcases Finset.mem_insert.mp hd2 with h2eq | hd2'
      · subst d2
        have h1ne : d1 ≠ d := by intro h'; rw [h'] at hd1'; exact hdED hd1'
        rw [addEdge_endD, Function.update_of_ne h1ne] at hx1
        rw [addEdge_endD, Function.update_self] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact hu_notends (mem_ends.mpr ⟨d1, hd1', hx1⟩)
        · exact hv_notends (mem_ends.mpr ⟨d1, hd1', hx1⟩)
      · have h1ne : d1 ≠ d := by intro h'; rw [h'] at hd1'; exact hdED hd1'
        have h2ne : d2 ≠ d := by intro h'; rw [h'] at hd2'; exact hdED hd2'
        rw [addEdge_endD, Function.update_of_ne h1ne] at hx1
        rw [addEdge_endD, Function.update_of_ne h2ne] at hx2
        exact hX.match_disj d1 hd1' d2 hd2' hne x hx1 hx2
  · -- ihe
    intro x S hS
    exact hX.ihe x S hS
  · -- acyclic
    intro x hx
    have hmem : ∀ y z, mem (addEdge X d u v) y z ↔ mem X y z := by
      intro y z
      unfold mem
      rw [addEdge_iota]
    exact hX.acyclic x ((reach1_of_mem_iff hmem).1 hx)

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma ends_addFreshPair {X : Net Name} {d : Name} {u a : Name} (hd : d ∉ X.ED) :
    ends (addFreshPair X u a d) = insert u (insert a (ends X)) := by
  ext x
  simp only [ends, addFreshPair_ED, addFreshPair_endD, Finset.mem_biUnion, Finset.mem_insert]
  constructor
  · rintro ⟨e, he | he, hxe⟩
    · subst he
      rw [Function.update_self] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
      rcases hxe with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hne : e ≠ d := fun h' => hd (h' ▸ he)
      rw [Function.update_of_ne hne] at hxe
      exact Or.inr (Or.inr ⟨e, he, hxe⟩)
  · rintro (rfl | rfl | ⟨e, he, hxe⟩)
    · exact ⟨d, Or.inl rfl, by rw [Function.update_self]; simp⟩
    · exact ⟨d, Or.inl rfl, by rw [Function.update_self]; simp⟩
    · refine ⟨e, Or.inr he, ?_⟩
      have hne : e ≠ d := fun h' => hd (h' ▸ he)
      rw [Function.update_of_ne hne]
      exact hxe

lemma stage_addFreshPair {X : Net Name} (hX : Stage X) {u a d : Name}
    (hu : u ∈ unmatched X) (ha : Fresh X a) (hd : Fresh X d) (had : a ≠ d)
    (hud : u ≠ d) (huad : u ≠ a) :
    Stage (addFreshPair X u a d) := by
  have hduV : d ∉ X.V := hd.1
  have hdED : d ∉ X.ED := hd.2.1
  have hdEL : d ∉ X.EL := hd.2.2
  have hauV : a ∉ X.V := ha.1
  have haED : a ∉ X.ED := ha.2.1
  have haEL : a ∉ X.EL := ha.2.2
  have huV : u ∈ X.V := (hX.unmatched_zero hu).1
  have hui : X.iota u = ∅ := (hX.unmatched_zero hu).2
  have hu_notends : u ∉ ends X := hX.not_endpoint_of_unmatched hu
  have hWF := hX.wf
  constructor
  · -- WF
    constructor
    · rw [addFreshPair_V, addFreshPair_ED, Finset.disjoint_left]
      intro x hxV hxE
      rw [Finset.mem_insert] at hxV
      rw [Finset.mem_insert] at hxE
      rcases hxE with rfl | hxE
      · rcases hxV with rfl | hxV
        · exact had rfl
        · exact hduV hxV
      · rcases hxV with rfl | hxV
        · exact haED hxE
        · exact (Finset.disjoint_left.mp hWF.disj_V_ED hxV) hxE
    · rw [addFreshPair_V, addFreshPair_EL, Finset.disjoint_left]
      intro x hxV hxL
      rw [Finset.mem_insert] at hxV
      rcases hxV with rfl | hxV
      · exact haEL hxL
      · exact (Finset.disjoint_left.mp hWF.disj_V_EL hxV) hxL
    · rw [addFreshPair_ED, addFreshPair_EL, Finset.disjoint_left]
      intro x hxE hxL
      rw [Finset.mem_insert] at hxE
      rcases hxE with rfl | hxE
      · exact hdEL hxL
      · exact (Finset.disjoint_left.mp hWF.disj_ED_EL hxE) hxL
    · intro e he
      rw [addFreshPair_ED, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [addFreshPair_endD, Function.update_self]
        simp [huad]
      · have hne : e ≠ d := by intro h'; rw [h'] at he; exact hdED he
        rw [addFreshPair_endD, Function.update_of_ne hne]
        exact hWF.endD_card e he
    · intro e he
      rw [addFreshPair_ED, Finset.mem_insert] at he
      rcases he with rfl | he
      · rw [addFreshPair_endD, Function.update_self]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_insert_of_mem huV
        · exact Finset.mem_insert_self _ _
      · have hne : e ≠ d := by intro h'; rw [h'] at he; exact hdED he
        rw [addFreshPair_endD, Function.update_of_ne hne]
        intro x hx
        exact Finset.mem_insert_of_mem (hWF.endD_sub e he hx)
    · intro e he; rw [addFreshPair_EL] at he; exact hWF.endL_card e he
    · intro e he x hx
      rw [addFreshPair_EL] at he
      exact Finset.mem_insert_of_mem (hWF.endL_sub e he x hx)
    · -- isSub
      intro x hxV S hS
      rw [addFreshPair_V] at hxV
      have hxV' : x ∈ X.V := by
        rcases Finset.mem_insert.mp hxV with hxeq | hx
        · rw [hxeq] at hS
          rw [addFreshPair_iota, hWF.iota_empty a hauV] at hS
          exact (Finset.notMem_empty _ hS).elim
        · exact hx
      have h0 := hWF.isSub x hxV' S hS
      rcases h0 with ⟨ht, he, hD, hL⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro y hy; exact Finset.mem_insert_of_mem (ht hy)
      · intro e he2
        rcases Finset.mem_union.mp (he he2) with hED | hEL
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hED)
        · exact Finset.mem_union_right _ hEL
      · intro e he2 heY
        rw [addFreshPair_ED, Finset.mem_insert] at heY
        rcases heY with rfl | heY
        · rcases Finset.mem_union.mp (he he2) with hED | hEL
          · exact absurd hED hdED
          · exact absurd hEL hdEL
        · rw [addFreshPair_endD]
          have hne : e ≠ d := by intro h'; rw [h'] at heY; exact hdED heY
          rw [Function.update_of_ne hne]
          exact hD e he2 heY
      · intro e he2 heL
        exact hL e he2 heL
    · intro x hx
      rw [addFreshPair_V] at hx
      rw [addFreshPair_iota]
      have hx' : x ∉ X.V := fun h => hx (Finset.mem_insert_of_mem h)
      exact hWF.iota_empty x hx'
    · intro e he
      rw [addFreshPair_ED, Finset.mem_insert, not_or] at he
      rcases he with ⟨hed, heED⟩
      rw [addFreshPair_endD, Function.update_of_ne hed]
      exact hWF.endD_empty e heED
    · intro e he
      rw [addFreshPair_EL] at he
      exact hWF.endL_zero e he
  · -- endpoints_zero
    intro e he x hxe
    rw [addFreshPair_ED, Finset.mem_insert] at he
    rcases he with rfl | he
    · rw [addFreshPair_endD, Function.update_self] at hxe
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
      rw [addFreshPair_iota]
      rcases hxe with hx | hx
      · rw [hx]; exact hui
      · rw [hx]; exact hWF.iota_empty a hauV
    · have hne : e ≠ d := by intro h'; rw [h'] at he; exact hdED he
      rw [addFreshPair_endD, Function.update_of_ne hne] at hxe
      exact hX.endpoints_zero e he x hxe
  · -- match_disj
    intro d1 hd1 d2 hd2 hne x hx1 hx2
    rw [addFreshPair_ED] at hd1 hd2
    rcases Finset.mem_insert.mp hd1 with h1eq | hd1'
    · subst d1
      rcases Finset.mem_insert.mp hd2 with h2eq | hd2'
      · exact hne h2eq.symm
      · rw [addFreshPair_endD, Function.update_self] at hx1
        have h2ne : d2 ≠ d := by intro h'; rw [h'] at hd2'; exact hdED hd2'
        rw [addFreshPair_endD, Function.update_of_ne h2ne] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with hx | hx
        · rw [hx] at hx2
          exact hu_notends (mem_ends.mpr ⟨d2, hd2', hx2⟩)
        · rw [hx] at hx2
          exact hauV (hWF.endD_sub d2 hd2' hx2)
    · rcases Finset.mem_insert.mp hd2 with h2eq | hd2'
      · subst d2
        have h1ne : d1 ≠ d := by intro h'; rw [h'] at hd1'; exact hdED hd1'
        rw [addFreshPair_endD, Function.update_of_ne h1ne] at hx1
        rw [addFreshPair_endD, Function.update_self] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with hx | hx
        · rw [hx] at hx1
          exact hu_notends (mem_ends.mpr ⟨d1, hd1', hx1⟩)
        · rw [hx] at hx1
          exact hauV (hWF.endD_sub d1 hd1' hx1)
      · have h1ne : d1 ≠ d := by intro h'; rw [h'] at hd1'; exact hdED hd1'
        have h2ne : d2 ≠ d := by intro h'; rw [h'] at hd2'; exact hdED hd2'
        rw [addFreshPair_endD, Function.update_of_ne h1ne] at hx1
        rw [addFreshPair_endD, Function.update_of_ne h2ne] at hx2
        exact hX.match_disj d1 hd1' d2 hd2' hne x hx1 hx2
  · -- ihe
    intro x S hS
    exact hX.ihe x S hS
  · -- acyclic
    intro x hx
    have hmem : ∀ y z, mem (addFreshPair X u a d) y z ↔ mem X y z := by
      intro y z
      unfold mem
      rw [addFreshPair_iota]
    exact hX.acyclic x ((reach1_of_mem_iff hmem).1 hx)

end DLR

/-! ===== from Pair.lean ===== -/

/-!
# R3: pairing up unmatched terms

We define the number `extraEdges X = ⌈|unmatched X|/2⌉` of difference edges
to add in order to match up all unmatched terms, and prove how a single
`addEdge` / `addFreshPair` step shrinks `unmatched`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! `ceilHalf` and `extraEdges` are defined in `Spec.lean`. -/

lemma card_le_two_mul_ceilHalf (n : Nat) : n ≤ 2 * ceilHalf n := by
  unfold ceilHalf
  have h := Nat.div_add_mod n 2
  have h2 : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  omega

lemma ceilHalf_eq_of_even {m : Nat} (h : m % 2 = 0) : ceilHalf m = m / 2 := by
  unfold ceilHalf; omega

lemma ceilHalf_eq_of_odd {m : Nat} (h : m % 2 = 1) : ceilHalf m = m / 2 + 1 := by
  unfold ceilHalf; omega

/-! ### Effect of `addEdge` on `zeroIota`, `ends`, `unmatched` -/

lemma zeroIota_addEdge (X : Net Name) (d u v : Name) :
    zeroIota (addEdge X d u v) = zeroIota X := by
  unfold zeroIota
  rw [addEdge_V, addEdge_iota]

lemma unmatched_addEdge {X : Net Name} {d u v : Name}
    (hu : u ∈ unmatched X) (hv : v ∈ unmatched X) (huv : u ≠ v)
    (hd : d ∉ X.ED) :
    unmatched (addEdge X d u v) = ((unmatched X).erase u).erase v := by
  ext x
  rw [mem_unmatched, zeroIota_addEdge, ends_addEdge hd]
  rw [Finset.mem_erase, Finset.mem_erase]
  have hu' := hu
  have hv' := hv
  rw [mem_unmatched] at hu' hv'
  constructor
  · rintro ⟨hx0, hx1⟩
    rw [Finset.mem_insert, Finset.mem_insert] at hx1
    have hu_strict : x ≠ u := fun h => hx1 (Or.inl (by rw [h]))
    have hv_strict : x ≠ v := fun h => hx1 (Or.inr (Or.inl (by rw [h])))
    have hx_notends : x ∉ ends X := fun h => hx1 (Or.inr (Or.inr h))
    refine ⟨hv_strict, hu_strict, ?_⟩
    rw [mem_unmatched]
    exact ⟨hx0, hx_notends⟩
  · rintro ⟨hv_ne, hu_ne, hx⟩
    rw [mem_unmatched] at hx
    refine ⟨hx.1, ?_⟩
    rw [Finset.mem_insert, Finset.mem_insert]
    rintro (h | h | h)
    · exact hu_ne h
    · exact hv_ne h
    · exact hx.2 h

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Effect of `addFreshPair` on `unmatched` -/

lemma zeroIota_addFreshPair {X : Net Name} (hX : WF X) {u a d : Name}
    (ha : a ∉ X.V) :
    zeroIota (addFreshPair X u a d) = insert a (zeroIota X) := by
  unfold zeroIota
  rw [addFreshPair_V, addFreshPair_iota]
  ext x
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, Finset.mem_insert]
  by_cases hxa : x = a
  · subst hxa
    constructor
    · intro _; exact Or.inl rfl
    · intro _; exact ⟨Or.inl rfl, by simp [hX.iota_empty x ha]⟩
  · constructor
    · rintro ⟨hxV, hxi⟩
      rcases hxV with h | hxXV
      · exact absurd h hxa
      · exact Or.inr ⟨hxXV, hxi⟩
    · rintro (h | ⟨hxXV, hxi⟩)
      · exact absurd h hxa
      · exact ⟨Or.inr hxXV, hxi⟩

lemma zeroIota_subset_V (X : Net Name) : zeroIota X ⊆ X.V := by
  intro x hx; exact (mem_zeroIota.mp hx).1

lemma unmatched_subset_V (X : Net Name) : unmatched X ⊆ X.V := by
  intro x hx; exact (mem_zeroIota.mp (mem_unmatched.mp hx).1).1

lemma mem_unmatched_iff (X : Net Name) (x : Name) :
    x ∈ unmatched X ↔ x ∈ zeroIota X ∧ x ∉ ends X := mem_unmatched

lemma unmatched_addFreshPair {X : Net Name} (hX : WF X) {u a d : Name}
    (hu : u ∈ unmatched X) (ha : a ∉ X.V) (hd : d ∉ X.ED) :
    unmatched (addFreshPair X u a d) = (unmatched X).erase u := by
  ext x
  rw [mem_unmatched, zeroIota_addFreshPair hX ha, Finset.mem_erase, mem_unmatched]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hxa : x ≠ a := by
      intro h; subst h
      apply hx2
      rw [ends_addFreshPair hd]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hx0 : x ∈ zeroIota X := by
      rcases Finset.mem_insert.mp hx1 with h | h
      · exact absurd h hxa
      · exact h
    have hxu : x ≠ u := by
      intro h; subst h
      apply hx2
      rw [ends_addFreshPair hd]
      exact Finset.mem_insert_self _ _
    have hxend : x ∉ ends X := by
      intro h
      apply hx2
      rw [ends_addFreshPair hd]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    exact ⟨hxu, hx0, hxend⟩
  · rintro ⟨hxu, hx0, hxend⟩
    constructor
    · exact Finset.mem_insert_of_mem hx0
    · rw [ends_addFreshPair hd]
      rw [Finset.mem_insert, Finset.mem_insert]
      rintro (h | h | h)
      · exact hxu h
      · exact ha (h ▸ (mem_zeroIota.mp hx0).1)
      · exact hxend h

/-- **Odd unmatched count.** Remove `u`, add a fresh partner `a`; the count
drops by one and the new count is even. -/
lemma unmatched_card_odd_step {X : Net Name} (hX : WF X) {u a d : Name}
    (hu : u ∈ unmatched X) (ha : a ∉ X.V) (haE : a ∉ X.ED) (haL : a ∉ X.EL)
    (hdV : d ∉ X.V) (hd : d ∉ X.ED) (hdL : d ∉ X.EL) (had : a ≠ d) :
    (unmatched (addFreshPair X u a d)).card = (unmatched X).card - 1 := by
  rw [unmatched_addFreshPair hX hu ha hd, Finset.card_erase_of_mem hu]

/-- **Even positive unmatched count.** Remove a pair `u v` with `u ≠ v`; the
count drops by two. -/
lemma unmatched_card_even_step {X : Net Name} {d u v : Name}
    (hu : u ∈ unmatched X) (hv : v ∈ unmatched X) (huv : u ≠ v)
    (hd : d ∉ X.ED) :
    (unmatched (addEdge X d u v)).card = (unmatched X).card - 2 := by
  rw [unmatched_addEdge hu hv huv hd]
  have hcard1 : ((unmatched X).erase u).card = (unmatched X).card - 1 :=
    Finset.card_erase_of_mem hu
  have hv' : v ∈ (unmatched X).erase u := by
    rw [Finset.mem_erase]
    exact ⟨huv.symm, hv⟩
  have hcard2 : (((unmatched X).erase u).erase v).card
      = ((unmatched X).erase u).card - 1 := Finset.card_erase_of_mem hv'
  rw [hcard2, hcard1]
  omega

end DLR

/-! ===== from R3.lean ===== -/

/-!
# R3: completing an embeddable target's deficiency

Every network satisfying `Stage` embeds into a network `H` with `Stage H` and
`unmatched H = ∅` (hence `H` is admissible and constructible by R1), using
exactly `extraEdges X = ⌈|unmatched X|/2⌉` extra difference edges.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma mapSub_id (S : Sub Name) : mapSub id S = S := by
  cases S with
  | mk t er => simp [mapSub]

lemma emb_id_addEdge {X : Net Name} {d u v : Name} (hd : d ∉ X.ED) :
    Emb id X (addEdge X d u v) where
  inj := fun _ _ h => h
  V_mem := fun x hx => hx
  ED_mem := fun e he => Finset.mem_insert_of_mem he
  EL_mem := fun e he => he
  endD_img := by
    intro e he
    have hne : e ≠ d := fun h' => hd (h' ▸ he)
    show (X.endD e).image id = (addEdge X d u v).endD e
    rw [addEdge_endD, Function.update_of_ne hne]
    simp
  endL_img := by
    intro e he
    show Multiset.map id (X.endL e) = (addEdge X d u v).endL e
    rw [addEdge_endL]
    simp
  iota_img := by
    intro x hx S hS
    rw [addEdge_iota]
    rw [mapSub_id]
    exact hS

lemma emb_id_addFreshPair {X : Net Name} {u a d : Name} (hd : d ∉ X.ED) :
    Emb id X (addFreshPair X u a d) where
  inj := fun _ _ h => h
  V_mem := fun x hx => Finset.mem_insert_of_mem hx
  ED_mem := fun e he => Finset.mem_insert_of_mem he
  EL_mem := fun e he => he
  endD_img := by
    intro e he
    have hne : e ≠ d := fun h' => hd (h' ▸ he)
    show (X.endD e).image id = (addFreshPair X u a d).endD e
    rw [addFreshPair_endD, Function.update_of_ne hne]
    simp
  endL_img := by
    intro e he
    show Multiset.map id (X.endL e) = (addFreshPair X u a d).endL e
    rw [addFreshPair_endL]
    simp
  iota_img := by
    intro x hx S hS
    rw [addFreshPair_iota]
    rw [mapSub_id]
    exact hS

lemma emb_id_trans {X Y Z : Net Name} (h1 : Emb id X Y) (h2 : Emb id Y Z) : Emb id X Z := by
  have hcomp := h1.comp h2
  -- hcomp : Emb (id ∘ id) X Z; id ∘ id = id definitionally?
  exact hcomp

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma freshPair_of_notV [Infinite Name] (X : Net Name) :
    ∃ a d, a ∉ X.V ∧ a ∉ X.ED ∧ a ∉ X.EL ∧
      d ∉ X.V ∧ d ∉ X.ED ∧ d ∉ X.EL ∧ a ≠ d := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (X.V ∪ X.ED ∪ X.EL)
  have haV : a ∉ X.V := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have haE : a ∉ X.ED := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have haL : a ∉ X.EL := fun h => ha (Finset.mem_union_right _ h)
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (insert a (X.V ∪ X.ED ∪ X.EL))
  have hdV : d ∉ X.V := fun h => hd (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hdE : d ∉ X.ED := fun h => hd (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  have hdL : d ∉ X.EL := fun h => hd (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have had : a ≠ d := fun h' => hd (h' ▸ Finset.mem_insert_self _ _)
  exact ⟨a, d, haV, haE, haL, hdV, hdE, hdL, had⟩

lemma freshEdge_of_unmatched [Infinite Name] (X : Net Name) :
    ∃ d, d ∉ X.ED ∧ d ∉ X.EL ∧ d ∉ X.V := by
  obtain ⟨a, d, haV, haE, haL, hdV, hdE, hdL, _⟩ := freshPair_of_notV (Name := Name) X
  exact ⟨d, hdE, hdL, hdV⟩

lemma exists_pair_of_two_le {X : Net Name} (h : 2 ≤ (unmatched X).card) :
    ∃ u v, u ∈ unmatched X ∧ v ∈ unmatched X ∧ u ≠ v := by
  have h1 : 1 < (unmatched X).card := by omega
  rw [Finset.one_lt_card] at h1
  rcases h1 with ⟨u, hu, v, hv, huv⟩
  exact ⟨u, v, hu, hv, huv⟩

lemma exists_single_of_one {X : Net Name} (h : (unmatched X).card = 1) :
    ∃ u, unmatched X = {u} := by
  rw [Finset.card_eq_one] at h
  exact h

/-- **R3 existence.**  Every stage network embeds into a host that is stage and
has no unmatched terms, with the predicted number of difference edges. -/
theorem r3_exists [Infinite Name] {X : Net Name} (hX : Stage X) :
    ∃ H, Stage H ∧ unmatched H = ∅ ∧ Emb id X H ∧
      H.ED.card = X.ED.card + extraEdges X ∧ H.EL = X.EL ∧ H.iota = X.iota := by
  suffices h : ∀ k, ∀ (X : Net Name), Stage X → (unmatched X).card = k →
      ∃ H, Stage H ∧ unmatched H = ∅ ∧ Emb id X H ∧
        H.ED.card = X.ED.card + extraEdges X ∧ H.EL = X.EL ∧ H.iota = X.iota by
    exact h _ X hX rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro X hX hk
      by_cases h0 : (unmatched X).card = 0
      · have hun : unmatched X = ∅ := Finset.card_eq_zero.mp h0
        exact ⟨X, hX, hun, Emb.id_emb X, by simp [extraEdges, ceilHalf, hun], rfl, rfl⟩
      · by_cases h1 : (unmatched X).card = 1
        · obtain ⟨u, hu⟩ := exists_single_of_one h1
          have hu_un : u ∈ unmatched X := by rw [hu]; simp
          have huV : u ∈ X.V := (hX.unmatched_zero hu_un).1
          obtain ⟨a, d, haV, haE, haL, hdV, hdE, hdL, had⟩ := freshPair_of_notV X
          have hua : u ≠ a := by
            intro h'; rw [h'] at huV; exact haV huV
          have hud : u ≠ d := by
            intro h'; rw [h'] at huV; exact hdV huV
          have hX' : Stage (addFreshPair X u a d) :=
            stage_addFreshPair hX hu_un ⟨haV, haE, haL⟩ ⟨hdV, hdE, hdL⟩ had hud hua
          have hun' : unmatched (addFreshPair X u a d) = ∅ := by
            rw [unmatched_addFreshPair hX.wf hu_un haV hdE, hu]
            simp
          have hemb : Emb id X (addFreshPair X u a d) := emb_id_addFreshPair hdE
          refine ⟨addFreshPair X u a d, hX', hun', hemb, ?_, addFreshPair_EL X u a d, addFreshPair_iota X u a d⟩
          rw [addFreshPair_ED, Finset.card_insert_of_notMem hdE]
          unfold extraEdges
          have hc1 : ceilHalf (unmatched X).card = 1 := by
            rw [h1]; unfold ceilHalf; simp
          rw [hc1]
        · have h2 : 2 ≤ (unmatched X).card := by omega
          obtain ⟨u, v, hu, hv, huv⟩ := exists_pair_of_two_le h2
          obtain ⟨d, hdE, hdL, hdV⟩ := freshEdge_of_unmatched X
          have hX' : Stage (addEdge X d u v) :=
            stage_addEdge hX hu hv huv ⟨hdV, hdE, hdL⟩
          have hun' : unmatched (addEdge X d u v) = ((unmatched X).erase u).erase v :=
            unmatched_addEdge hu hv huv hdE
          have hcard' : (unmatched (addEdge X d u v)).card = (unmatched X).card - 2 :=
            unmatched_card_even_step hu hv huv hdE
          have hk' : (unmatched (addEdge X d u v)).card = k - 2 := by rw [hcard', hk]
          obtain ⟨H, hH, hHun, hHemb, hHED, hHEL, hHiota⟩ :=
            ih (k - 2) (by omega) (addEdge X d u v) hX' hk'
          refine ⟨H, hH, hHun, ?_, ?_, ?_, ?_⟩
          · exact (emb_id_addEdge hdE).comp hHemb
          · rw [hHED, addEdge_ED, Finset.card_insert_of_notMem hdE]
            have hextra : extraEdges X = 1 + extraEdges (addEdge X d u v) := by
              unfold extraEdges
              have e1 : (unmatched X).card = k := hk
              have e2 : (unmatched (addEdge X d u v)).card = k - 2 := hk'
              rw [e1, e2]
              unfold ceilHalf
              omega
            rw [hextra]
            ring
          · rw [hHEL, addEdge_EL]
          · rw [hHiota, addEdge_iota]

end DLR



/-!
# R3: bridge between `Embeddable` and `Stage`, and the host theorem
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma admissible_of_unmatched_empty {H : Net Name} (hH : Stage H)
    (h0 : unmatched H = ∅) :
    WF H ∧ Matching H ∧ InternalsHaveEdges H ∧ Acyclic H :=
  ⟨hH.wf, hH.matching_of_unmatched_empty h0, hH.ihe, hH.acyclic⟩

lemma ends_card {X : Net Name} (hX : Stage X) :
    (ends X).card = 2 * X.ED.card := by
  unfold ends
  rw [Finset.card_biUnion]
  · have hconst : ∀ d ∈ X.ED, (X.endD d).card = 2 := fun d hd => hX.wf.endD_card d hd
    rw [Finset.sum_congr rfl (fun d hd => hconst d hd), Finset.sum_const_nat (fun _ _ => rfl)]
    ring
  · intro d hd d' hd' hne
    rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxd hxd'
    exact hX.match_disj d hd d' hd' hne x hxd hxd'

lemma zeroIota_card {X : Net Name} (hX : Stage X) :
    (zeroIota X).card = 2 * X.ED.card + (unmatched X).card := by
  have hsub : unmatched X ⊆ zeroIota X := Stage.unmatched_subset_zero
  have hsu := Finset.card_sdiff_add_card_eq_card hsub
  have hdiff : zeroIota X \ unmatched X = ends X := by
    ext x
    rw [Finset.mem_sdiff, mem_unmatched]
    constructor
    · rintro ⟨h0, h1⟩
      by_cases hxend : x ∈ ends X
      · exact hxend
      · exact absurd ⟨h0, hxend⟩ h1
    · intro hx
      have hz : x ∈ zeroIota X := mem_zeroIota.mpr (hX.ends_zero hx)
      exact ⟨hz, fun h => h.2 hx⟩
  rw [hdiff, ends_card hX] at hsu
  omega

lemma ceilHalf_two_mul_add (d m : Nat) :
    ceilHalf (2 * d + m) = d + ceilHalf m := by
  unfold ceilHalf
  have h1 := Nat.div_add_mod m 2
  have h2 : m % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt m (by omega))
  omega

/-- **R3:** every embeddable network embeds into a constructible host whose
difference edges number `⌈k/2⌉`, where `k` is the number of terms of `X` with
empty internals. -/
theorem r3_host [Infinite Name] {X : Net Name} (hX : WF X) (he : Embeddable X) :
    ∃ H, Reachable H ∧ Emb id X H ∧
      H.ED.card = ceilHalf (zeroIota X).card ∧ H.EL = X.EL ∧ H.iota = X.iota := by
  rcases he with ⟨N, hN, hembN⟩
  rcases hembN with ⟨f, hf⟩
  rcases reachable_conditions hN with ⟨hWFN, hmN, hiN, haN⟩
  have hstage : Stage X := hf.stage hX hWFN hmN hiN haN
  rcases r3_exists hstage with ⟨H, hH, hun, hemb, hED, hHEL, hHiota⟩
  have hadm := admissible_of_unmatched_empty hH hun
  rcases hadm with ⟨hWF, hM, hI, hA⟩
  have hreach : Reachable H := (constructible_iff hWF).mp ⟨hM, hI, hA⟩
  refine ⟨H, hreach, hemb, ?_, hHEL, hHiota⟩
  rw [hED]
  have hcard := zeroIota_card hstage
  have hextra : extraEdges X = ceilHalf (unmatched X).card := rfl
  rw [hextra]
  have hz : (zeroIota X).card = 2 * X.ED.card + (unmatched X).card := hcard
  rw [hz, ceilHalf_two_mul_add]

theorem embeddable_iff_stage [Infinite Name] {X : Net Name} (hX : WF X) :
    Embeddable X ↔ Stage X := by
  constructor
  · rintro ⟨N, hN, hembN⟩
    rcases hembN with ⟨f, hf⟩
    rcases reachable_conditions hN with ⟨hWFN, hmN, hiN, haN⟩
    exact hf.stage hX hWFN hmN hiN haN
  · intro hstage
    rcases r3_exists hstage with ⟨H, hH, hun, hemb, hED, hHEL, hHiota⟩
    have hadm := admissible_of_unmatched_empty hH hun
    rcases hadm with ⟨hWF, hM, hI, hA⟩
    have hreach : Reachable H := (constructible_iff hWF).mp ⟨hM, hI, hA⟩
    exact ⟨H, hreach, id, hemb⟩

end DLR


/-!
# R4: lower bound and minimum raw length

For an embeddable `X` with `k = |zeroIota X|` terms without internals, the
minimum length of a derivation whose endpoint contains a copy of `X` is
`⌈k/2⌉ + |E_L(X)| + Σ_x |ι(x)|`.

The lower bound counts, for any embedding `f : X ↪ N` into a constructible
`N`:

* of the `k` source terms without internals, let `q` have images with
  nonempty internals; the remaining `k - q` images are distinct endpoints of
  difference edges of `N`, so `|E_D(N)| ≥ ⌈(k-q)/2⌉`;
* the `q` images contribute at least one internal entry each, on top of the
  `Σ_x |ι_X(x)|` distinct image entries;
* `|E_L(N)| ≥ |E_L(X)|` by injectivity.

Since `⌈(k-q)/2⌉ + q ≥ ⌈k/2⌉`, this gives the lower bound; `r3_host` attains
it.  The minimum is `sInf` of the energies of reachable hosts, because every
derivation from the empty network to `N` has length `energy N`.
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Arithmetic helpers for `ceilHalf` -/

lemma ceilHalf_eq (n : Nat) : ceilHalf n = (n + 1) / 2 := by
  unfold ceilHalf
  have h := Nat.div_add_mod n 2
  have h2 : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  omega

lemma ceilHalf_mono {a b : Nat} (h : a ≤ b) : ceilHalf a ≤ ceilHalf b := by
  rw [ceilHalf_eq, ceilHalf_eq]
  exact Nat.div_le_div_right (by omega)

lemma ceilHalf_le_of_le_two_mul {m n : Nat} (h : m ≤ 2 * n) : ceilHalf m ≤ n := by
  rw [ceilHalf_eq]
  omega

/-! ### Image counting -/

lemma mapSub_injective {f : Name → Name} (hf : Function.Injective f) :
    Function.Injective (mapSub f) := by
  intro S S' h
  cases S with
  | mk t e =>
    cases S' with
    | mk t' e' =>
      simp only [mapSub, Sub.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h1' : t = t' := Finset.image_injective hf h1
      have h2' : e = e' := Finset.image_injective hf h2
      rw [h1', h2']

lemma card_iota_image {X : Net Name} {x : Name} {f : Name → Name}
    (hf : Function.Injective f) :
    ((X.iota x).image (mapSub f)).card = (X.iota x).card :=
  Finset.card_image_of_injOn (fun _ _ _ _ h => mapSub_injective hf h)

lemma sum_iota_image_le {X N : Net Name} {f : Name → Name} (hf : Emb f X N) :
    (∑ x ∈ X.V, (X.iota x).card) ≤ ∑ y ∈ N.V, (N.iota y).card := by
  have hmem : ∀ x ∈ X.V, (X.iota x).image (mapSub f) ⊆ N.iota (f x) := by
    intro x hx S hS
    rcases Finset.mem_image.mp hS with ⟨S0, hS0, rfl⟩
    exact hf.iota_img x hx S0 hS0
  have hstep : (∑ x ∈ X.V, (X.iota x).card) ≤ ∑ x ∈ X.V, (N.iota (f x)).card := by
    apply Finset.sum_le_sum
    intro x hx
    calc (X.iota x).card = ((X.iota x).image (mapSub f)).card :=
          (card_iota_image hf.inj).symm
      _ ≤ (N.iota (f x)).card := Finset.card_le_card (hmem x hx)
  have himg : ∑ y ∈ X.V.image f, (N.iota y).card = ∑ x ∈ X.V, (N.iota (f x)).card :=
    Finset.sum_image (f := fun y => (N.iota y).card) (g := f)
      (fun _ _ _ _ h => hf.inj h)
  have hsub : X.V.image f ⊆ N.V := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hf.V_mem x hx
  calc (∑ x ∈ X.V, (X.iota x).card) ≤ ∑ x ∈ X.V, (N.iota (f x)).card := hstep
    _ = ∑ y ∈ X.V.image f, (N.iota y).card := himg.symm
    _ ≤ ∑ y ∈ N.V, (N.iota y).card :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

lemma card_EL_le_of_emb {X N : Net Name} {f : Name → Name} (hf : Emb f X N) :
    X.EL.card ≤ N.EL.card := by
  have hsub : X.EL.image f ⊆ N.EL := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e0, he0, rfl⟩
    exact hf.EL_mem e0 he0
  calc X.EL.card = (X.EL.image f).card :=
        (Finset.card_image_of_injOn (fun _ _ _ _ h => hf.inj h)).symm
    _ ≤ N.EL.card := Finset.card_le_card hsub

/-! ### Endpoint count of a matching network -/

lemma ends_card_of_matching {N : Net Name} (h : WF N) (hm : Matching N) :
    (ends N).card = 2 * N.ED.card := by
  unfold ends
  rw [Finset.card_biUnion]
  · have hconst : ∀ d ∈ N.ED, (N.endD d).card = 2 := fun d hd => h.endD_card d hd
    rw [Finset.sum_congr rfl (fun d hd => hconst d hd), Finset.sum_const_nat (fun _ _ => rfl)]
    ring
  · intro d hd d' hd' hne
    rw [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxd hxd'
    have hxV : x ∈ N.V := h.endD_sub d hd hxd
    exact hne (endD_unique hm hxV hd' hxd' hd hxd)

/-! ### Two classes of image terms -/

/-- Source terms without internals whose images have a nonempty internal set. -/
noncomputable def qset (N : Net Name) (f : Name → Name) (X : Net Name) : Finset Name := by
  classical
  exact (zeroIota X).filter (fun x => (N.iota (f x)).Nonempty)

/-- Source terms without internals whose images have an empty internal set. -/
noncomputable def dset (N : Net Name) (f : Name → Name) (X : Net Name) : Finset Name :=
  zeroIota X \ qset N f X

lemma mem_qset {N : Net Name} {f : Name → Name} {X : Net Name} {x : Name} :
    x ∈ qset N f X ↔ x ∈ zeroIota X ∧ (N.iota (f x)).Nonempty := by
  unfold qset
  rw [Finset.mem_filter]

lemma mem_dset {N : Net Name} {f : Name → Name} {X : Net Name} {x : Name} :
    x ∈ dset N f X ↔ x ∈ zeroIota X ∧ N.iota (f x) = ∅ := by
  unfold dset
  rw [Finset.mem_sdiff, mem_qset]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    by_contra hne
    exact h1 ⟨h0, Finset.ne_empty_iff_nonempty.mp hne⟩
  · rintro ⟨h0, hE⟩
    refine ⟨h0, ?_⟩
    rintro ⟨_, hne⟩
    obtain ⟨a, ha⟩ := hne
    rw [hE] at ha
    exact Finset.notMem_empty a ha

lemma qset_subset_zero (N : Net Name) (f : Name → Name) (X : Net Name) :
    qset N f X ⊆ zeroIota X := fun _ hx => (mem_qset.mp hx).1

lemma qset_subset_V (N : Net Name) (f : Name → Name) (X : Net Name) :
    qset N f X ⊆ X.V := fun _ hx => (mem_zeroIota.mp (mem_qset.mp hx).1).1

/-! ### The lower bound -/

/-- **R4 lower bound.**  For any embedding of `X` into a network whose
difference edges form a matching, the energy of the host is at least
`⌈k/2⌉ + |E_L(X)| + Σ_x |ι_X(x)|`. -/
theorem lower_bound {X N : Net Name} {f : Name → Name}
    (hN : WF N) (hmN : Matching N) (hf : Emb f X N) :
    ceilHalf (zeroIota X).card + X.EL.card + (∑ x ∈ X.V, (X.iota x).card) ≤ energy N := by
  set k := (zeroIota X).card
  set q := (qset N f X).card
  set d := (dset N f X).card
  have hQsub : qset N f X ⊆ zeroIota X := qset_subset_zero N f X
  have hQsubV : qset N f X ⊆ X.V := qset_subset_V N f X
  have hkd : d + q = k := Finset.card_sdiff_add_card_eq_card hQsub
  -- (1) difference edges: the `d` images are distinct endpoints in `ends N`
  have hAsub : (dset N f X).image f ⊆ ends N := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rw [mem_dset] at hx
    rcases hx with ⟨hx0, hxi⟩
    have hxV : x ∈ X.V := (mem_zeroIota.mp hx0).1
    have hfxV : f x ∈ N.V := hf.V_mem x hxV
    obtain ⟨e, he, hxe⟩ := exists_endD_of_iota_empty hmN hfxV hxi
    exact mem_ends.mpr ⟨e, he, hxe⟩
  have hAcard : ((dset N f X).image f).card = d :=
    Finset.card_image_of_injOn (f := f) (s := dset N f X) (fun _ _ _ _ h => hf.inj h)
  have hd_le : d ≤ (ends N).card := by
    rw [← hAcard]
    exact Finset.card_le_card hAsub
  have hED : ceilHalf d ≤ N.ED.card := by
    rw [ends_card_of_matching hN hmN] at hd_le
    exact ceilHalf_le_of_le_two_mul hd_le
  -- (2) link edges
  have hEL : X.EL.card ≤ N.EL.card := card_EL_le_of_emb hf
  -- (3) internal entries: `Σ |ι_X| + q ≤ Σ |ι_N|`
  have hmem : ∀ x ∈ X.V, (X.iota x).image (mapSub f) ⊆ N.iota (f x) := by
    intro x hx S hS
    rcases Finset.mem_image.mp hS with ⟨S0, hS0, rfl⟩
    exact hf.iota_img x hx S0 hS0
  have hIeq : (∑ x ∈ X.V, (X.iota x).card) =
      ∑ x ∈ X.V \ qset N f X, (X.iota x).card := by
    have hs := Finset.sum_sdiff (s₁ := qset N f X) (s₂ := X.V)
      (f := fun x => (X.iota x).card) hQsubV
    have hq0 : ∑ x ∈ qset N f X, (X.iota x).card = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxi : X.iota x = ∅ := (mem_zeroIota.mp (hQsub hx)).2
      simp [hxi]
    rw [hq0, add_zero] at hs
    exact hs.symm
  have hstep1 : (∑ x ∈ X.V \ qset N f X, (X.iota x).card) ≤
      ∑ x ∈ X.V \ qset N f X, (N.iota (f x)).card := by
    apply Finset.sum_le_sum
    intro x hx
    have hxV : x ∈ X.V := (Finset.mem_sdiff.mp hx).1
    calc (X.iota x).card = ((X.iota x).image (mapSub f)).card :=
          (card_iota_image hf.inj).symm
      _ ≤ (N.iota (f x)).card := Finset.card_le_card (hmem x hxV)
  have hstep2 : (∑ x ∈ X.V \ qset N f X, (N.iota (f x)).card) + q ≤
      ∑ x ∈ X.V, (N.iota (f x)).card := by
    have hs := Finset.sum_sdiff (s₁ := qset N f X) (s₂ := X.V)
      (f := fun x => (N.iota (f x)).card) hQsubV
    have hq : q ≤ ∑ x ∈ qset N f X, (N.iota (f x)).card := by
      have hq' : ∀ x ∈ qset N f X, 1 ≤ (N.iota (f x)).card := by
        intro x hx
        exact Finset.card_pos.mpr (mem_qset.mp hx).2
      calc q = ∑ x ∈ qset N f X, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ x ∈ qset N f X, (N.iota (f x)).card := Finset.sum_le_sum hq'
    omega
  have hstep3 : (∑ x ∈ X.V, (N.iota (f x)).card) ≤ ∑ y ∈ N.V, (N.iota y).card := by
    have himg : ∑ y ∈ X.V.image f, (N.iota y).card = ∑ x ∈ X.V, (N.iota (f x)).card :=
      Finset.sum_image (f := fun y => (N.iota y).card) (g := f)
        (fun _ _ _ _ h => hf.inj h)
    have hsub : X.V.image f ⊆ N.V := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hf.V_mem x hx
    calc (∑ x ∈ X.V, (N.iota (f x)).card) = ∑ y ∈ X.V.image f, (N.iota y).card := himg.symm
      _ ≤ ∑ y ∈ N.V, (N.iota y).card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum : (∑ x ∈ X.V, (X.iota x).card) + q ≤ ∑ y ∈ N.V, (N.iota y).card := by
    rw [hIeq]
    omega
  -- (4) `⌈k⌉ ≤ ⌈d⌉ + q`
  have hCeil : ceilHalf k ≤ ceilHalf d + q := by
    have hkd' : k = d + q := hkd.symm
    rw [hkd']
    have hle : d + q ≤ d + 2 * q := by omega
    calc ceilHalf (d + q) ≤ ceilHalf (d + 2 * q) := ceilHalf_mono hle
      _ = ceilHalf (2 * q + d) := by rw [Nat.add_comm]
      _ = q + ceilHalf d := ceilHalf_two_mul_add q d
      _ = ceilHalf d + q := Nat.add_comm _ _
  unfold energy
  omega

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Attainment and the minimum raw length -/

lemma sum_iota_eq_of_emb_id {X H : Net Name} (hX : WF X) (hemb : Emb id X H)
    (hι : H.iota = X.iota) :
    (∑ y ∈ H.V, (H.iota y).card) = ∑ x ∈ X.V, (X.iota x).card := by
  rw [hι]
  symm
  apply Finset.sum_subset (s₁ := X.V) (s₂ := H.V)
  · intro x hx
    exact hemb.V_mem x hx
  · intro y _ hyX
    rw [hX.iota_empty y hyX]
    rfl

/-- **R4 attainment.**  The energy of the host produced by R3 equals the
claimed formula. -/
theorem energy_host [Infinite Name] {X : Net Name} (hX : WF X) (he : Embeddable X) :
    ∃ H, Reachable H ∧ Embeds X H ∧
      energy H = ceilHalf (zeroIota X).card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  apply Exists.elim (r3_host hX he)
  intro H hH
  obtain ⟨hreach, hemb, hED, hEL, hι⟩ := hH
  refine ⟨H, hreach, ⟨id, hemb⟩, ?_⟩
  have hsum := sum_iota_eq_of_emb_id hX hemb hι
  show H.ED.card + H.EL.card + ∑ y ∈ H.V, (H.iota y).card = _
  rw [hED, hEL, hsum]

/-! `rawLen` is defined in `Spec.lean`. -/

/-- **R4: minimum raw length.**  For an embeddable `X`,
`|X|₀ = ⌈k/2⌉ + |E_L(X)| + I_X`. -/
theorem min_raw_length [Infinite Name] {X : Net Name} (hX : WF X) (he : Embeddable X) :
    rawLen X = ceilHalf (zeroIota X).card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  classical
  set F := ceilHalf (zeroIota X).card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card
  set s : Set Nat := { n : Nat | ∃ N, Reachable N ∧ Embeds X N ∧ energy N = n }
  have hne : s.Nonempty := by
    rcases energy_host hX he with ⟨H, hreach, hemp, hE⟩
    exact ⟨energy H, H, hreach, hemp, rfl⟩
  show sInf s = F
  have hle : sInf s ≤ F := by
    apply Nat.sInf_le
    rcases energy_host hX he with ⟨H, hreach, hemp, hE⟩
    exact ⟨H, hreach, hemp, hE⟩
  have hge : F ≤ sInf s := by
    apply le_csInf hne
    intro n hn
    rcases hn with ⟨N, hreach, hemp, hEn⟩
    rcases hemp with ⟨f, hf⟩
    rcases reachable_conditions hreach with ⟨hWFN, hmN, _, _⟩
    have hlb := lower_bound hWFN hmN hf
    rw [← hEn]
    exact hlb
  exact le_antisymm hle hge

/-- For a constructible target the formula reduces to
`|E_D| + |E_L| + I`. -/
theorem min_raw_length_constructible [Infinite Name] {X : Net Name} (hX : WF X) (hR : Reachable X) :
    rawLen X = X.ED.card + X.EL.card + ∑ x ∈ X.V, (X.iota x).card := by
  have he : Embeddable X := ⟨X, hR, id, Emb.id_emb X⟩
  rw [min_raw_length hX he]
  rcases reachable_conditions hR with ⟨hWF, hm, _, _⟩
  have hzero : zeroIota X = ends X := by
    ext x
    rw [mem_ends, mem_zeroIota]
    constructor
    · rintro ⟨hxV, hxi⟩
      exact exists_endD_of_iota_empty hm hxV hxi
    · rintro ⟨e, he, hxe⟩
      exact ⟨hWF.endD_sub e he hxe, iota_empty_of_diffDegree_pos hm (hWF.endD_sub e he hxe)
        (diffDegree_pos_of_mem he hxe)⟩
  have hk : (zeroIota X).card = 2 * X.ED.card := by
    rw [hzero]
    exact ends_card_of_matching hWF hm
  rw [hk]
  have hc : ceilHalf (2 * X.ED.card) = X.ED.card := by
    unfold ceilHalf
    omega
  rw [hc]

end DLR

/-!
# R2: commutation of rule instances

Instances are encoded by `Op`, a datatype mirroring the five rules with their
data.  `Op.Valid N op` says that `op` is applicable at `N` and `Op.net N op`
is the result of applying it.  `Op.outputs` is the set of fresh names
introduced by the instance (empty for `R⁰`).
-/

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! `Op`, `Op.net`, `Op.Valid`, `Op.outputs` are defined in `Spec.lean`. -/

@[simp] lemma net_d1 (N : Net Name) (a b d : Name) :
    (Op.d1 a b d).net N = addD N a b d := rfl
@[simp] lemma net_dx (N : Net Name) (x a b d : Name) :
    (Op.dx x a b d).net N = addD N a b d := rfl
@[simp] lemma net_lnk (N : Net Name) (a b l : Name) :
    (Op.lnk a b l).net N = addL N a b l := rfl
@[simp] lemma net_rnew (N : Net Name) (S : Sub Name) (t : Name) :
    (Op.rnew S t).net N = addRnew N S t := rfl
@[simp] lemma net_reuse (N : Net Name) (S : Sub Name) (t : Name) :
    (Op.reuse S t).net N = addRreuse N S t := rfl

@[simp] lemma valid_d1 (N : Net Name) (a b d : Name) :
    (Op.d1 a b d).Valid N ↔ N.V = ∅ ∧ Fresh N a ∧ Fresh N b ∧ Fresh N d ∧
      a ≠ b ∧ d ≠ a ∧ d ≠ b := Iff.rfl
@[simp] lemma valid_dx (N : Net Name) (x a b d : Name) :
    (Op.dx x a b d).Valid N ↔ x ∈ N.V ∧ Fresh N a ∧ Fresh N b ∧ Fresh N d ∧
      a ≠ b ∧ d ≠ a ∧ d ≠ b := Iff.rfl
@[simp] lemma valid_lnk (N : Net Name) (a b l : Name) :
    (Op.lnk a b l).Valid N ↔ a ∈ N.V ∧ b ∈ N.V ∧ Fresh N l := Iff.rfl
@[simp] lemma valid_rnew (N : Net Name) (S : Sub Name) (t : Name) :
    (Op.rnew S t).Valid N ↔ IsSub N S ∧ S.edges.Nonempty ∧ Fresh N t := Iff.rfl
@[simp] lemma valid_reuse (N : Net Name) (S : Sub Name) (t : Name) :
    (Op.reuse S t).Valid N ↔ IsSub N S ∧ S.edges.Nonempty ∧ t ∈ N.V ∧
      N.iota t ≠ ∅ ∧ S ∉ N.iota t ∧ ¬ cl N S t := Iff.rfl

@[simp] lemma outputs_d1 (a b d : Name) : (Op.d1 a b d).outputs = {a, b, d} := rfl
@[simp] lemma outputs_dx (x a b d : Name) : (Op.dx x a b d).outputs = {a, b, d} := rfl
@[simp] lemma outputs_lnk (a b l : Name) : (Op.lnk a b l).outputs = {l} := rfl
@[simp] lemma outputs_rnew (S : Sub Name) (t : Name) : (Op.rnew S t).outputs = {t} := rfl
@[simp] lemma outputs_reuse (S : Sub Name) (t : Name) : (Op.reuse S t).outputs = ∅ := rfl

/-- `op` produces a legal step from `N`. -/
theorem Op.step_of_valid {N : Net Name} {op : Op Name} (h : op.Valid N) :
    Step N (op.net N) := by
  cases op with
  | d1 a b d =>
      obtain ⟨hV, ha, hb, hd, hab, hda, hdb⟩ := h
      exact Step.d1 N hV a b d ha hb hd hab hda hdb
  | dx x a b d =>
      obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h
      exact Step.d N x hx a b d ha hb hd hab hda hdb
  | lnk a b l =>
      obtain ⟨ha, hb, hl⟩ := h
      exact Step.link N a b ha hb l hl
  | rnew S t =>
      obtain ⟨hS, hne, ht⟩ := h
      exact Step.rNew N S t hS hne ht
  | reuse S t =>
      obtain ⟨hS, hne, htV, htne, hnotin, hcl⟩ := h
      exact Step.rReuse N S t hS hne htV htne hnotin hcl

lemma wf_net_of_valid {N : Net Name} {op : Op Name} (hWF : WF N) (h : op.Valid N) :
    WF (op.net N) := by
  exact WF_step hWF (Op.step_of_valid h)

/-! ### Freshness after applying an instance -/

lemma free_of_notMem_outputs {N : Net Name} {op : Op Name} {x : Name}
    (h : x ∉ op.outputs) (hV : x ∉ N.V) (hE : x ∉ N.ED) (hL : x ∉ N.EL) :
    Fresh (op.net N) x := by
  cases op with
  | d1 a b d =>
      simp only [outputs_d1, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨ha, hb, hd⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · intro hx
        rw [net_d1, addD_V, Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact ha rfl
        · exact hb rfl
        · exact hV hx
      · intro hx
        rw [net_d1, addD_ED, Finset.mem_insert] at hx
        exact hx.elim (fun h' => hd h') hE
      · simpa [net_d1, addD_EL] using hL
  | dx x0 a b d =>
      simp only [outputs_dx, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨ha, hb, hd⟩ := h
      refine ⟨?_, ?_, ?_⟩
      · intro hx
        rw [net_dx, addD_V, Finset.mem_insert, Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact ha rfl
        · exact hb rfl
        · exact hV hx
      · intro hx
        rw [net_dx, addD_ED, Finset.mem_insert] at hx
        exact hx.elim (fun h' => hd h') hE
      · simpa [net_dx, addD_EL] using hL
  | lnk a b l =>
      simp only [outputs_lnk, Finset.mem_singleton] at h
      refine ⟨?_, ?_, ?_⟩
      · simpa [net_lnk, addL_V] using hV
      · simpa [net_lnk, addL_ED] using hE
      · intro hx
        rw [net_lnk, addL_EL, Finset.mem_insert] at hx
        exact hx.elim (fun h' => h h') hL
  | rnew S t =>
      simp only [outputs_rnew, Finset.mem_singleton] at h
      refine ⟨?_, ?_, ?_⟩
      · intro hx
        rw [net_rnew, addRnew_V, Finset.mem_insert] at hx
        exact hx.elim (fun h' => h h') hV
      · simpa [net_rnew, addRnew_ED] using hE
      · simpa [net_rnew, addRnew_EL] using hL
  | reuse S t =>
      exact ⟨by simpa [net_reuse, addRreuse_V] using hV, by simpa [net_reuse, addRreuse_ED] using hE,
        by simpa [net_reuse, addRreuse_EL] using hL⟩

lemma free_of_fresh {N : Net Name} {op : Op Name} {x : Name}
    (h : Fresh N x) (hx : x ∉ op.outputs) : Fresh (op.net N) x :=
  free_of_notMem_outputs hx h.1 h.2.1 h.2.2

/-! ### No second instance when `D₁` applies -/

lemma valid_d1_only {N : Net Name} (hWF : WF N) (hV : N.V = ∅)
    {op : Op Name} (h : op.Valid N) : ∃ a b d, op = Op.d1 a b d := by
  cases op with
  | d1 a b d => exact ⟨a, b, d, rfl⟩
  | dx x a b d => exact absurd (by simpa [hV] using h.1) (Finset.notMem_empty x)
  | lnk a b l => exact absurd (by simpa [hV] using h.1) (Finset.notMem_empty a)
  | rnew S t =>
      exfalso
      obtain ⟨hS, hne, _⟩ := h
      obtain ⟨e, he⟩ := hne
      have heU : e ∈ N.ED ∪ N.EL := hS.2.1 he
      rcases Finset.mem_union.mp heU with hE | hL
      · have hsub := hS.2.2.1 e he hE
        have hc := hWF.endD_card e hE
        have hsub' : N.endD e ⊆ N.V := hsub.trans hS.1
        have hsub0 : N.endD e = ∅ := Finset.subset_empty.mp (hV ▸ hsub')
        rw [hsub0] at hc; simp at hc
      · have hc := hWF.endL_card e hL
        obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (s := N.endL e) (by
          intro h0; rw [h0] at hc; simp at hc)
        have hyV := hWF.endL_sub e hL y hy
        rw [hV] at hyV
        exact Finset.notMem_empty y hyV
  | reuse S t => exact absurd (by simpa [hV] using h.2.2.1) (Finset.notMem_empty t)



/-! ### Component lemmas for a single instance -/

lemma subset_insert_insert {α : Type} [DecidableEq α] (a b : α) (s : Finset α) :
    s ⊆ insert a (insert b s) := by
  intro x hx; simp [hx]

lemma r2_V_subset (N : Net Name) (op : Op Name) : N.V ⊆ (op.net N).V := by
  cases op with
  | d1 a b d => exact subset_insert_insert a b N.V
  | dx a b c d => exact subset_insert_insert b c N.V
  | lnk a b l => exact Finset.Subset.refl N.V
  | rnew S t => exact Finset.subset_insert t N.V
  | reuse S t => exact Finset.Subset.refl N.V

lemma r2_ED_subset (N : Net Name) (op : Op Name) : N.ED ⊆ (op.net N).ED := by
  cases op with
  | d1 a b d => exact Finset.subset_insert d N.ED
  | dx a b c d => exact Finset.subset_insert d N.ED
  | lnk a b l => exact Finset.Subset.refl N.ED
  | rnew S t => exact Finset.Subset.refl N.ED
  | reuse S t => exact Finset.Subset.refl N.ED

lemma r2_EL_subset (N : Net Name) (op : Op Name) : N.EL ⊆ (op.net N).EL := by
  cases op with
  | d1 a b d => exact Finset.Subset.refl N.EL
  | dx a b c d => exact Finset.Subset.refl N.EL
  | lnk a b l => exact Finset.subset_insert l N.EL
  | rnew S t => exact Finset.Subset.refl N.EL
  | reuse S t => exact Finset.Subset.refl N.EL

lemma update_iota_subset {N : Net Name} (hN : WF N) (f : Name → Finset (Sub Name)) (a b x : Name)
    (hf : f = N.iota) (ha : f a = ∅) (hb : f b = ∅) :
    f x ⊆ Function.update (Function.update f a ∅) b ∅ x := by
  by_cases hxb : x = b
  · subst hxb; rw [Function.update_self]; simp [hb]
  · rw [Function.update_of_ne hxb]
    by_cases hxa : x = a
    · subst hxa; rw [Function.update_self]; simp [ha]
    · rw [Function.update_of_ne hxa]

lemma r2_iota_mono {N : Net Name} {op : Op Name} (hWF : WF N) (hv : op.Valid N) (x : Name) :
    N.iota x ⊆ (op.net N).iota x := by
  cases op with
  | d1 a b d =>
      obtain ⟨_, ha, hb, _, hab, _, _⟩ := hv
      have hia : N.iota a = ∅ := hWF.iota_empty a ha.1
      have hib : N.iota b = ∅ := hWF.iota_empty b hb.1
      simp only [Op.net, addD_iota]
      exact update_iota_subset hWF N.iota a b x rfl hia hib
  | dx x0 a b d =>
      obtain ⟨_, ha, hb, _, hab, _, _⟩ := hv
      have hia : N.iota a = ∅ := hWF.iota_empty a ha.1
      have hib : N.iota b = ∅ := hWF.iota_empty b hb.1
      simp only [Op.net, addD_iota]
      exact update_iota_subset hWF N.iota a b x rfl hia hib
  | lnk a b l => simp [Op.net, addL_iota]
  | rnew S t =>
      obtain ⟨_, _, ht⟩ := hv
      have hit : N.iota t = ∅ := hWF.iota_empty t ht.1
      simp only [Op.net, addRnew_iota]
      by_cases hxt : x = t
      · subst hxt; rw [Function.update_self]; simp [hit]
      · rw [Function.update_of_ne hxt]
  | reuse S t =>
      simp only [Op.net, addRreuse_iota]
      by_cases hxt : x = t
      · subst hxt; rw [Function.update_self]; simp
      · rw [Function.update_of_ne hxt]

lemma r2_mem_old {N : Net Name} {op : Op Name} (hWF : WF N) (hv : op.Valid N) {y x : Name} :
    mem N y x → mem (op.net N) y x := by
  intro h
  rcases h with ⟨S, hS, hy⟩
  exact ⟨S, r2_iota_mono hWF hv x hS, hy⟩


/-! ### How `mem`, `Reach`, and `cl` change under a single instance -/

lemma reach_mono {r q : Name → Name → Prop} (hrel : ∀ a b, r a b → q a b)
    {a b : Name} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen q a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (hrel _ _ hs)

lemma reach_attach {N N' : Net Name} {t : Name} {A : Finset Name}
    (hmem : ∀ y x, mem N' y x ↔ mem N y x ∨ (x = t ∧ y ∈ A)) (y w : Name) :
    Reach N' y w ↔ Reach N y w ∨ (Reach N t w ∧ ∃ z ∈ A, Reach N y z) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Relation.ReflTransGen.refl)
    | tail hbc hstep ih =>
      case _ b c =>
      rcases ih with h1 | ⟨htb, z, hzA, hyz⟩
      · rcases (hmem _ _).1 hstep with h1' | ⟨hct, hbA⟩
        · exact Or.inl (Relation.ReflTransGen.tail h1 h1')
        · refine Or.inr ⟨?_, b, hbA, h1⟩
          rw [hct]
          exact Relation.ReflTransGen.refl
      · rcases (hmem _ _).1 hstep with h1' | ⟨hct, hbA⟩
        · exact Or.inr ⟨Relation.ReflTransGen.tail htb h1', z, hzA, hyz⟩
        · refine Or.inr ⟨?_, z, hzA, hyz⟩
          rw [hct]
          exact Relation.ReflTransGen.refl
  · have hlift : ∀ {u v : Name}, Reach N u v → Reach N' u v :=
      fun h' => reach_mono (fun a b h => (hmem a b).2 (Or.inl h)) h'
    rintro (h | ⟨htw, z, hzA, hyz⟩)
    · exact hlift h
    · have hstep : mem N' z t := (hmem z t).2 (Or.inr ⟨rfl, hzA⟩)
      have h1 : Reach N' y t := Relation.ReflTransGen.tail (hlift hyz) hstep
      exact Relation.ReflTransGen.trans h1 (hlift htw)

lemma cl_attach {N N' : Net Name} {t : Name} {A : Finset Name} {S' : Sub Name}
    (hmem : ∀ y x, mem N' y x ↔ mem N y x ∨ (x = t ∧ y ∈ A)) (t' : Name) :
    cl N' S' t' ↔ cl N S' t' ∨ (cl N S' t ∧ ∃ z ∈ A, Reach N t' z) := by
  unfold cl
  constructor
  · rintro ⟨w, hw, hr⟩
    rcases (reach_attach hmem t' w).1 hr with h | ⟨htw, z, hzA, htz⟩
    · exact Or.inl ⟨w, hw, h⟩
    · exact Or.inr ⟨⟨w, hw, htw⟩, z, hzA, htz⟩
  · rintro (⟨w, hw, hr⟩ | ⟨⟨w, hw, htw⟩, z, hzA, htz⟩)
    · exact ⟨w, hw, (reach_attach hmem t' w).2 (Or.inl hr)⟩
    · exact ⟨w, hw, (reach_attach hmem t' w).2 (Or.inr ⟨htw, z, hzA, htz⟩)⟩

lemma reach_eq_of_notV {N : Net Name} (h : WF N) {t : Name} (ht : t ∉ N.V) {w : Name}
    (hr : Reach N t w) : w = t := by
  induction hr with
  | refl => rfl
  | tail hb hs ih =>
    subst ih
    exact absurd (mem_mem_V h hs) ht

lemma cl_eq_of_notV {N : Net Name} (h : WF N) {t : Name} (ht : t ∉ N.V) {S : Sub Name}
    (hS : IsSub N S) : ¬ cl N S t := by
  rintro ⟨w, hw, hr⟩
  have hwV : w ∈ N.V := hS.1 hw
  have hwt : w = t := reach_eq_of_notV h ht hr
  exact ht (hwt ▸ hwV)

lemma mem_addRnew_iff (N : Net Name) (h : WF N) {S : Sub Name} {t : Name} (ht : Fresh N t) :
    ∀ y x, mem (addRnew N S t) y x ↔ mem N y x ∨ (x = t ∧ y ∈ S.terms) := by
  intro y x
  by_cases hxt : x = t
  · subst hxt
    rw [mem_addRnew_self h ht]
    constructor
    · rintro (h1 | h1); exact Or.inl h1; exact Or.inr ⟨rfl, h1⟩
    · rintro (h1 | ⟨_, h1⟩); exact Or.inl h1; exact Or.inr h1
  · rw [mem_addRnew_old y x hxt]
    constructor
    · intro h1; exact Or.inl h1
    · rintro (h1 | ⟨h', _⟩); exact h1; exact absurd h' hxt

lemma cl_addRnew {N : Net Name} (h : WF N) {S : Sub Name} {t : Name} (ht : Fresh N t)
    (S' : Sub Name) (t' : Name) :
    cl (addRnew N S t) S' t' ↔
      cl N S' t' ∨ (cl N S' t ∧ ∃ z ∈ S.terms, Reach N t' z) :=
  cl_attach (mem_addRnew_iff N h ht) t'

lemma cl_addRreuse {N : Net Name} {S : Sub Name} {t : Name}
    (S' : Sub Name) (t' : Name) :
    cl (addRreuse N S t) S' t' ↔
      cl N S' t' ∨ (cl N S' t ∧ ∃ z ∈ S.terms, Reach N t' z) :=
  cl_attach (fun y x => mem_addRreuse_iff_val (N := N) (S := S) (t := t) y x) t'

lemma mem_addD_iff' {N : Net Name} (h : WF N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hab : a ≠ b) :
    ∀ y x, mem (addD N a b d) y x ↔ mem N y x :=
  fun y x => mem_addD_iff h ha hb hab y x

lemma reach_addD {N : Net Name} (h : WF N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hab : a ≠ b) (y w : Name) :
    Reach (addD N a b d) y w ↔ Reach N y w := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact Relation.ReflTransGen.tail ih ((mem_addD_iff h ha hb hab _ _).1 hs)
  · intro hr
    exact reach_mono (fun x y hxy => (mem_addD_iff h ha hb hab x y).2 hxy) hr

lemma cl_addD {N : Net Name} (h : WF N) {a b d : Name}
    (ha : Fresh N a) (hb : Fresh N b) (hab : a ≠ b) (S : Sub Name) (t : Name) :
    cl (addD N a b d) S t ↔ cl N S t := by
  unfold cl
  constructor
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (reach_addD h ha hb hab t w).1 hr⟩
  · rintro ⟨w, hw, hr⟩
    exact ⟨w, hw, (reach_addD h ha hb hab t w).2 hr⟩

lemma cl_addL (N : Net Name) {a b l : Name} (S : Sub Name) (t : Name) :
    cl (addL N a b l) S t ↔ cl N S t :=
  Iff.rfl


/-! ### Extensionality of networks -/

theorem Net.ext {N M : Net Name} (hN : WF N) (hM : WF M)
    (hV : N.V = M.V) (hED : N.ED = M.ED) (hEL : N.EL = M.EL)
    (hD : ∀ e ∈ N.ED, N.endD e = M.endD e)
    (hL : ∀ e ∈ N.EL, N.endL e = M.endL e)
    (hI : ∀ x ∈ N.V, N.iota x = M.iota x) : N = M := by
  cases N with | mk V ED EL endD endL iota =>
  cases M with | mk V' ED' EL' endD' endL' iota' =>
  simp only at hV hED hEL
  subst hV; subst hED; subst hEL
  have hDfun : endD = endD' := by
    funext e
    by_cases he : e ∈ ED
    · exact hD e he
    · exact (hN.endD_empty e he).trans (hM.endD_empty e he).symm
  have hLfun : endL = endL' := by
    funext e
    by_cases he : e ∈ EL
    · exact hL e he
    · exact (hN.endL_zero e he).trans (hM.endL_zero e he).symm
  have hIfun : iota = iota' := by
    funext x
    by_cases hx : x ∈ V
    · exact hI x hx
    · exact (hN.iota_empty x hx).trans (hM.iota_empty x hx).symm
  subst hDfun; subst hLfun; subst hIfun
  rfl

/-! ### Commutation of primitive updates -/

lemma update3_comm' {α β : Type} [DecidableEq α] (f : α → β) {a b k : α} {x y v : β}
    (hbk : b ≠ k) (hak : a ≠ k) :
    Function.update (Function.update (Function.update f a x) b y) k v
      = Function.update (Function.update (Function.update f k v) a x) b y := by
  rw [Function.update_comm (a := b) (b := k) hbk]
  rw [Function.update_comm (a := a) (b := k) hak]

lemma update_swap {α β : Type} [DecidableEq α] (f : α → β) {a k : α} (h : a ≠ k) (x v : β) :
    Function.update (Function.update f a x) k v = Function.update (Function.update f k v) a x :=
  Function.update_comm h x v f

lemma update4_comm {α β : Type} [DecidableEq α] (f : α → β) {a b k l : α}
    (hak : a ≠ k) (hal : a ≠ l) (hbk : b ≠ k) (hbl : b ≠ l) {x y v w : β} :
    Function.update (Function.update (Function.update (Function.update f a x) b y) k v) l w
      = Function.update (Function.update (Function.update (Function.update f k v) l w) a x) b y := by
  funext z
  simp only [Function.update_apply]
  by_cases hza : z = a <;> by_cases hzb : z = b <;> by_cases hzk : z = k <;> by_cases hzl : z = l
  all_goals simp_all

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

/-! ### Components on old edges are unchanged by any instance -/

lemma endD_old_of_valid {N : Net Name} {op : Op Name} (hWF : WF N) (hv : op.Valid N)
    {e : Name} (he : e ∈ N.ED) : (op.net N).endD e = N.endD e := by
  cases op with
  | d1 a b d =>
      obtain ⟨_, _, _, hd, _, _, _⟩ := hv
      have hne : e ≠ d := fun h => hd.2.1 (h ▸ he)
      simp [Op.net, addD_endD, Function.update_of_ne hne]
  | dx a b c d =>
      obtain ⟨_, _, _, hd, _, _, _⟩ := hv
      have hne : e ≠ d := fun h => hd.2.1 (h ▸ he)
      simp [Op.net, addD_endD, Function.update_of_ne hne]
  | lnk a b l => simp [Op.net, addL_endD]
  | rnew S t => simp [Op.net, addRnew_endD]
  | reuse S t => simp [Op.net, addRreuse_endD]

lemma endL_old_of_valid {N : Net Name} {op : Op Name} (hWF : WF N) (hv : op.Valid N)
    {e : Name} (he : e ∈ N.EL) : (op.net N).endL e = N.endL e := by
  cases op with
  | d1 a b d => simp [Op.net, addD_endL]
  | dx a b c d => simp [Op.net, addD_endL]
  | lnk a b l =>
      obtain ⟨_, _, hl⟩ := hv
      have hne : e ≠ l := fun h => hl.2.2 (h ▸ he)
      simp [Op.net, addL_endL, Function.update_of_ne hne]
  | rnew S t => simp [Op.net, addRnew_endL]
  | reuse S t => simp [Op.net, addRreuse_endL]

lemma IsSub_mono {N : Net Name} {op : Op Name} (hWF : WF N) (hv : op.Valid N)
    {S : Sub Name} (hS : IsSub N S) : IsSub (op.net N) S := by
  have hWF' : WF (op.net N) := wf_net_of_valid hWF hv
  obtain ⟨ht, he, hD, hL⟩ := hS
  refine ⟨ht.trans (r2_V_subset N op), ?_, ?_, ?_⟩
  · intro e heS
    rcases Finset.mem_union.mp (he heS) with hE | hL'
    · exact Finset.mem_union_left _ (r2_ED_subset N op hE)
    · exact Finset.mem_union_right _ (r2_EL_subset N op hL')
  · intro e heS he'
    have hE : e ∈ N.ED := by
      by_contra hEN
      rcases Finset.mem_union.mp (he heS) with h1 | h2
      · exact hEN h1
      · exact Finset.disjoint_left.mp hWF'.disj_ED_EL he' (r2_EL_subset N op h2)
    rw [endD_old_of_valid hWF hv hE]
    exact hD e heS hE
  · intro e heS heL x hx
    have hL0 : e ∈ N.EL := by
      by_contra hLN
      rcases Finset.mem_union.mp (he heS) with h1 | h2
      · exact Finset.disjoint_left.mp hWF'.disj_ED_EL (r2_ED_subset N op h1) heL
      · exact hLN h2
    rw [endL_old_of_valid hWF hv hL0] at hx
    exact hL e heS hL0 x hx

end DLR

namespace DLR
open Finset

variable {Name : Type} [DecidableEq Name]

lemma upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a b : α} (v : β) (h : a ≠ b) :
    Function.update f a v b = f b := by
  rw [Function.update_apply]
  exact ite_eq_right_iff.mpr (fun hh => absurd hh.symm h)

lemma notMem_outputs_of_disj {op1 op2 : Op Name} (hdisj : Disjoint op1.outputs op2.outputs)
    {z : Name} (hz : z ∈ op1.outputs) : z ∉ op2.outputs :=
  fun hm => Finset.disjoint_left.mp hdisj hz hm

lemma valid_dx_after {N : Net Name} {op' : Op Name} {x a b d : Name}
    (h : (Op.dx x a b d).Valid N)
    (hdisj : Disjoint (Op.dx x a b d).outputs op'.outputs) :
    (Op.dx x a b d).Valid (op'.net N) := by
  obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h
  have ha' : a ∉ op'.outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
  have hb' : b ∉ op'.outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
  have hd' : d ∉ op'.outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
  exact ⟨r2_V_subset N op' hx, free_of_fresh ha ha', free_of_fresh hb hb', free_of_fresh hd hd',
    hab, hda, hdb⟩

lemma valid_lnk_after {N : Net Name} {op' : Op Name} {a b l : Name}
    (h : (Op.lnk a b l).Valid N)
    (hdisj : Disjoint (Op.lnk a b l).outputs op'.outputs) :
    (Op.lnk a b l).Valid (op'.net N) := by
  obtain ⟨ha, hb, hl⟩ := h
  have hl' : l ∉ op'.outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
  exact ⟨r2_V_subset N op' ha, r2_V_subset N op' hb, free_of_fresh hl hl'⟩

lemma valid_rnew_after {N : Net Name} {op' : Op Name} {S : Sub Name} {t : Name}
    (hWF : WF N) (h : (Op.rnew S t).Valid N) (h2 : op'.Valid N)
    (hdisj : Disjoint (Op.rnew S t).outputs op'.outputs) :
    (Op.rnew S t).Valid (op'.net N) := by
  obtain ⟨hS, hne, ht⟩ := h
  have ht' : t ∉ op'.outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
  exact ⟨IsSub_mono hWF h2 hS, hne, free_of_fresh ht ht'⟩

lemma upd3_swap {α β : Type} [DecidableEq α] (f : α → β) {a b k : α} {x y v : β}
    (hk : b ≠ k) (hk' : a ≠ k) :
    Function.update (Function.update (Function.update f a x) b y) k v
      = Function.update (Function.update (Function.update f k v) a x) b y := by
  rw [Function.update_comm (a := b) (b := k) hk]
  rw [Function.update_comm (a := a) (b := k) hk']

lemma addL_addD_comm (N : Net Name) (a b d p q l : Name) :
    addL (addD N a b d) p q l = addD (addL N p q l) a b d := by
  simp [addD, addL]

lemma addRnew_addD_comm (N : Net Name) (a b d : Name) (S : Sub Name) (t : Name)
    (hat : a ≠ t) (hbt : b ≠ t) :
    addRnew (addD N a b d) S t = addD (addRnew N S t) a b d := by
  simp only [addD, addRnew]
  rw [Finset.insert_comm t a, Finset.insert_comm t b]
  rw [upd3_swap N.iota (k := t) (x := ∅) (y := ∅) (v := {S}) hbt hat]

lemma addRreuse_addD_comm (N : Net Name) (a b d : Name) (S : Sub Name) (t : Name)
    (hat : a ≠ t) (hbt : b ≠ t) :
    addRreuse (addD N a b d) S t = addD (addRreuse N S t) a b d := by
  simp only [addD, addRreuse]
  have hv : Function.update (Function.update N.iota a ∅) b ∅ t = N.iota t := by
    rw [upd_ne _ _ hbt, upd_ne _ _ hat]
  rw [hv]
  rw [upd3_swap N.iota (k := t) (x := ∅) (y := ∅) (v := insert S (N.iota t)) hbt hat]

variable {Name : Type} [DecidableEq Name]


lemma iota_after_at_V {N : Net Name} {op : Op Name} (hv : op.Valid N)
    {t : Name} (ht : t ∈ N.V) :
    (op.net N).iota t = N.iota t ∨
      ∃ S0 : Sub Name, op = Op.reuse S0 t ∧ (op.net N).iota t = insert S0 (N.iota t) := by
  cases op with
  | d1 a b d =>
      obtain ⟨_, ha, hb, _, _, _, _⟩ := hv
      have hat : a ≠ t := fun h => ha.1 (h ▸ ht)
      have hbt : b ≠ t := fun h => hb.1 (h ▸ ht)
      left
      simp only [Op.net, addD_iota]
      rw [upd_ne _ _ hbt, upd_ne _ _ hat]
  | dx x a b d =>
      obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := hv
      have hat : a ≠ t := fun h => ha.1 (h ▸ ht)
      have hbt : b ≠ t := fun h => hb.1 (h ▸ ht)
      left
      simp only [Op.net, addD_iota]
      rw [upd_ne _ _ hbt, upd_ne _ _ hat]
  | lnk a b l =>
      left; simp [Op.net, addL_iota]
  | rnew S0 t0 =>
      obtain ⟨_, _, ht0⟩ := hv
      have ht0t : t0 ≠ t := fun h => ht0.1 (h ▸ ht)
      left
      simp only [Op.net, addRnew_iota]
      rw [upd_ne _ _ ht0t]
  | reuse S0 t0 =>
      by_cases h : t0 = t
      · right
        refine ⟨S0, by rw [h], ?_⟩
        subst h
        simp [Op.net, addRreuse_iota]
      · left
        simp only [Op.net, addRreuse_iota]
        rw [upd_ne _ _ h]

lemma cl_of_notV {N : Net Name} (hWF : WF N) {S : Sub Name} (hS : IsSub N S) {t : Name}
    (ht : t ∉ N.V) : ¬ cl N S t := by
  rintro ⟨w, hw, hr⟩
  have hwV : w ∈ N.V := hS.1 hw
  have hwt : w = t := reach_eq_of_notV hWF ht hr
  exact ht (hwt ▸ hwV)

lemma cl_addRnew_iff' {N : Net Name} (hWF : WF N) {S0 : Sub Name} {t0 : Name} (ht0 : Fresh N t0)
    {S : Sub Name} (hS : IsSub N S) (t : Name) :
    cl (addRnew N S0 t0) S t ↔ cl N S t := by
  rw [cl_addRnew hWF ht0]
  constructor
  · rintro (h | ⟨h, _⟩); exact h; exact absurd h (cl_of_notV hWF hS ht0.1)
  · exact Or.inl

lemma cl_addRreuse_iff' {N : Net Name} {S0 : Sub Name} {t0 : Name} {S : Sub Name} (t : Name) :
    cl (addRreuse N S0 t0) S t ↔ cl N S t ∨ (cl N S t0 ∧ cl N S0 t) := by
  rw [cl_addRreuse]
  constructor
  · rintro (h | ⟨h1, z, hz, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, ⟨z, hz, h2⟩⟩
  · rintro (h | ⟨h1, ⟨z, hz, h2⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, z, hz, h2⟩

lemma cl_after_reuse {N : Net Name} {S0 : Sub Name} {t0 : Name} (hWF : WF N) (hv : (Op.reuse S0 t0).Valid N)
    {S : Sub Name} (hS : IsSub N S) (t : Name) :
    cl ((Op.reuse S0 t0).net N) S t ↔
      cl N S t ∨ (cl N S t0 ∧ cl N S0 t) := by
  simpa [Op.net] using cl_addRreuse_iff' (N := N) (S0 := S0) (t0 := t0) (S := S) t

lemma cl_after_rnew {N : Net Name} {S0 : Sub Name} {t0 : Name} (hWF : WF N)
    (hv : (Op.rnew S0 t0).Valid N) {S : Sub Name} (hS : IsSub N S) (t : Name) :
    cl ((Op.rnew S0 t0).net N) S t ↔ cl N S t := by
  simpa [Op.net] using cl_addRnew_iff' hWF hv.2.2 hS t

lemma iota_addD_of_mem {N : Net Name} {a b d t : Name}
    (ht : a ≠ t) (htb : b ≠ t) : (addD N a b d).iota t = N.iota t := by
  simp only [addD_iota]
  rw [upd_ne _ _ htb, upd_ne _ _ ht]

lemma iota_addRnew_of_mem {N : Net Name} {S : Sub Name} {t0 t : Name} (h : t ≠ t0) :
    (addRnew N S t0).iota t = N.iota t := by
  simp only [addRnew_iota]
  exact upd_ne _ _ h.symm

lemma iota_addRreuse_of_mem {N : Net Name} {S : Sub Name} {t0 t : Name} (h : t ≠ t0) :
    (addRreuse N S t0).iota t = N.iota t := by
  simp only [addRreuse_iota]
  exact upd_ne _ _ h.symm

lemma iota_addRreuse_self {N : Net Name} {S : Sub Name} {t0 : Name} :
    (addRreuse N S t0).iota t0 = insert S (N.iota t0) := by
  simp only [addRreuse_iota]
  rw [Function.update_self]

lemma iota_addL {N : Net Name} {a b l : Name} : (addL N a b l).iota = N.iota := rfl

lemma valid_after_dx {N : Net Name} {x a b d : Name} (hWF : WF N)
    (h2 : (Op.dx x a b d).Valid N) {op1 : Op Name} (h1 : op1.Valid N)
    (hdisj : Disjoint op1.outputs (Op.dx x a b d).outputs) :
    op1.Valid ((Op.dx x a b d).net N) := by
  obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h2
  have hv2 : (Op.dx x a b d).Valid N := ⟨hx, ha, hb, hd, hab, hda, hdb⟩
  cases op1 with
  | d1 a1 b1 d1 => exact absurd h1.1 (by rw [h1.1] at hx; exact absurd hx (Finset.notMem_empty _))
  | dx x1 a1 b1 d1 =>
      obtain ⟨hx1, ha1, hb1, hd1, hab1, hda1, hdb1⟩ := h1
      have hxa1 : a1 ∉ (Op.dx x a b d).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      have hxb1 : b1 ∉ (Op.dx x a b d).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      have hxd1 : d1 ∉ (Op.dx x a b d).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      refine ⟨r2_V_subset N (Op.dx x a b d) hx1, free_of_fresh ha1 hxa1, free_of_fresh hb1 hxb1,
        free_of_fresh hd1 hxd1, hab1, hda1, hdb1⟩
  | lnk a1 b1 l1 =>
      obtain ⟨ha1, hb1, hl1⟩ := h1
      have hl1' : l1 ∉ (Op.dx x a b d).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      exact ⟨r2_V_subset N (Op.dx x a b d) ha1, r2_V_subset N (Op.dx x a b d) hb1,
        free_of_fresh hl1 hl1'⟩
  | rnew S1 t1 =>
      obtain ⟨hS1, hne1, ht1⟩ := h1
      have ht1' : t1 ∉ (Op.dx x a b d).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      exact ⟨IsSub_mono hWF hv2 hS1, hne1, free_of_fresh ht1 ht1'⟩
  | reuse S1 t1 =>
      obtain ⟨hS1, hne1, ht1V, ht1ne, hnotin, hcl⟩ := h1
      have hat : a ≠ t1 := fun h => ha.1 (h ▸ ht1V)
      have hbt : b ≠ t1 := fun h => hb.1 (h ▸ ht1V)
      refine ⟨IsSub_mono hWF hv2 hS1, hne1, r2_V_subset N (Op.dx x a b d) ht1V, ?_, ?_, ?_⟩
      · rw [Op.net, iota_addD_of_mem hat hbt]; exact ht1ne
      · rw [Op.net, iota_addD_of_mem hat hbt]; exact hnotin
      · rw [Op.net]
        exact fun h => hcl (by simpa [Op.net] using (cl_addD hWF ha hb hab S1 t1).1 h)

lemma valid_after_lnk {N : Net Name} {p q l : Name} (hWF : WF N)
    (h2 : (Op.lnk p q l).Valid N) {op1 : Op Name} (h1 : op1.Valid N)
    (hdisj : Disjoint op1.outputs (Op.lnk p q l).outputs) :
    op1.Valid ((Op.lnk p q l).net N) := by
  obtain ⟨hp, hq, hl⟩ := h2
  have hv2 : (Op.lnk p q l).Valid N := ⟨hp, hq, hl⟩
  cases op1 with
  | d1 a1 b1 d1 => exact absurd h1.1 (by rw [h1.1] at hp; exact absurd hp (Finset.notMem_empty _))
  | dx x1 a1 b1 d1 =>
      obtain ⟨hx1, ha1, hb1, hd1, hab1, hda1, hdb1⟩ := h1
      have ha1' : a1 ∉ (Op.lnk p q l).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      have hb1' : b1 ∉ (Op.lnk p q l).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      have hd1' : d1 ∉ (Op.lnk p q l).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      refine ⟨r2_V_subset N (Op.lnk p q l) hx1, free_of_fresh ha1 ha1', free_of_fresh hb1 hb1',
        free_of_fresh hd1 hd1', hab1, hda1, hdb1⟩
  | lnk a1 b1 l1 =>
      obtain ⟨ha1, hb1, hl1⟩ := h1
      have hl1' : l1 ∉ (Op.lnk p q l).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      exact ⟨r2_V_subset N (Op.lnk p q l) ha1, r2_V_subset N (Op.lnk p q l) hb1,
        free_of_fresh hl1 hl1'⟩
  | rnew S1 t1 =>
      obtain ⟨hS1, hne1, ht1⟩ := h1
      have ht1' : t1 ∉ (Op.lnk p q l).outputs := notMem_outputs_of_disj hdisj (by simp [Op.outputs])
      exact ⟨IsSub_mono hWF hv2 hS1, hne1, free_of_fresh ht1 ht1'⟩
  | reuse S1 t1 =>
      obtain ⟨hS1, hne1, ht1V, ht1ne, hnotin, hcl⟩ := h1
      refine ⟨IsSub_mono hWF hv2 hS1, hne1, r2_V_subset N (Op.lnk p q l) ht1V, ?_, ?_, ?_⟩
      · rw [Op.net, iota_addL]; exact ht1ne
      · rw [Op.net, iota_addL]; exact hnotin
      · rw [Op.net, cl_addL]; exact hcl

lemma upd4_swap2 {α β : Type} [DecidableEq α] (f : α → β) {a b k l : α} {x y v w : β}
    (hak : a ≠ k) (hal : a ≠ l) (hbk : b ≠ k) (hbl : b ≠ l) :
    Function.update (Function.update (Function.update (Function.update f a x) b y) k v) l w
      = Function.update (Function.update (Function.update (Function.update f k v) l w) a x) b y := by
  funext z; simp only [Function.update_apply]
  by_cases hza : z = a <;> by_cases hzb : z = b <;> by_cases hzk : z = k <;> by_cases hzl : z = l
  all_goals simp_all

lemma addD_addD_comm (N : Net Name) (a b d a' b' d' : Name)
    (hdd : d ≠ d') (haa : a ≠ a') (hba : b ≠ a') (hab' : a ≠ b') (hbb : b ≠ b') :
    addD (addD N a b d) a' b' d' = addD (addD N a' b' d') a b d := by
  simp only [addD]
  congr 1
  · ext v; simp only [Finset.mem_insert]; tauto
  · rw [Finset.insert_comm d' d]
  · exact Function.update_comm (a := d) (b := d') hdd {a, b} {a', b'} N.endD
  · rw [upd4_swap2 N.iota (a := a) (b := b) (k := a') (l := b') (x := ∅) (y := ∅) (v := ∅) (w := ∅)
      haa hab' hba hbb]

lemma addL_addL_comm (N : Net Name) (a b p q l l' : Name) (h : l ≠ l') :
    addL (addL N a b l) p q l' = addL (addL N p q l') a b l := by
  simp only [addL]
  rw [Finset.insert_comm l' l N.EL]
  congr 1
  rw [Function.update_comm (a := l') (b := l) h.symm]

lemma addRnew_addRnew_comm (N : Net Name) (S S' : Sub Name) (t t' : Name) (h : t ≠ t') :
    addRnew (addRnew N S t) S' t' = addRnew (addRnew N S' t') S t := by
  simp only [addRnew]
  rw [Finset.insert_comm t' t N.V]
  congr 1
  rw [Function.update_comm (a := t') (b := t) h.symm]

lemma addRreuse_addRnew_comm (N : Net Name) (S S' : Sub Name) (t t' : Name) (h : t' ≠ t) :
    addRreuse (addRnew N S t) S' t' = addRnew (addRreuse N S' t') S t := by
  simp only [addRnew, addRreuse]
  congr 1
  funext x
  simp only [Function.update_apply]
  by_cases hxt : x = t <;> by_cases hxt' : x = t' <;> simp_all

lemma addRreuse_addRreuse_comm (N : Net Name) (S S' : Sub Name) (t t' : Name) (h : t' ≠ t) :
    addRreuse (addRreuse N S t) S' t' = addRreuse (addRreuse N S' t') S t := by
  simp only [addRreuse]
  congr 1
  funext x
  simp only [Function.update_apply]
  by_cases hxt : x = t <;> by_cases hxt' : x = t' <;> simp_all

lemma addRreuse_addRreuse_same (N : Net Name) (S S' : Sub Name) (t : Name) :
    addRreuse (addRreuse N S t) S' t = addRreuse (addRreuse N S' t) S t := by
  simp only [addRreuse]
  congr 1
  funext x
  simp only [Function.update_apply]
  by_cases hxt : x = t <;> simp_all [Finset.insert_comm]

lemma addL_addRnew_comm (N : Net Name) (a b l : Name) (S : Sub Name) (t : Name) :
    addRnew (addL N a b l) S t = addL (addRnew N S t) a b l := by
  simp [addL, addRnew]

lemma addL_addRreuse_comm (N : Net Name) (a b l : Name) (S : Sub Name) (t : Name) :
    addRreuse (addL N a b l) S t = addL (addRreuse N S t) a b l := by
  simp [addL, addRreuse]

lemma not_rnew_of_emptyV {N : Net Name} (hWF : WF N) (hV : N.V = ∅)
    {S : Sub Name} {t : Name} : ¬ (Op.rnew S t).Valid N := by
  rintro ⟨hS, hne, _⟩
  obtain ⟨e, he⟩ := hne
  have heU : e ∈ N.ED ∪ N.EL := hS.2.1 he
  rcases Finset.mem_union.mp heU with hE | hL
  · have hsub : N.endD e ⊆ N.V := hWF.endD_sub e hE
    have h0 : N.endD e = ∅ := Finset.subset_empty.mp (hV ▸ hsub)
    have hc := hWF.endD_card e hE
    rw [h0] at hc; simp at hc
  · obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (s := N.endL e) (by
      intro h0; have hc := hWF.endL_card e hL; rw [h0] at hc; simp at hc)
    have hyV := hWF.endL_sub e hL y hy
    rw [hV] at hyV
    exact Finset.notMem_empty y hyV

lemma valid_after_rnew {N : Net Name} (hWF : WF N) {S : Sub Name} {t : Name}
    (h1 : (Op.rnew S t).Valid N) {op2 : Op Name} (h2 : op2.Valid N)
    (hdisj : Disjoint (Op.rnew S t).outputs op2.outputs) :
    op2.Valid ((Op.rnew S t).net N) := by
  have hv1 : (Op.rnew S t).Valid N := h1
  obtain ⟨hS, hne, ht⟩ := h1
  cases op2 with
  | d1 a b d =>
      exact absurd hv1 (not_rnew_of_emptyV hWF h2.1)
  | dx x a b d =>
      obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h2
      have ha' : a ∉ (Op.rnew S t).outputs := notMem_outputs_of_disj hdisj.symm (by simp [Op.outputs])
      have hb' : b ∉ (Op.rnew S t).outputs := notMem_outputs_of_disj hdisj.symm (by simp [Op.outputs])
      have hd' : d ∉ (Op.rnew S t).outputs := notMem_outputs_of_disj hdisj.symm (by simp [Op.outputs])
      exact ⟨r2_V_subset N (Op.rnew S t) hx, free_of_fresh ha ha', free_of_fresh hb hb',
        free_of_fresh hd hd', hab, hda, hdb⟩
  | lnk a b l =>
      obtain ⟨ha, hb, hl⟩ := h2
      have hl' : l ∉ (Op.rnew S t).outputs := notMem_outputs_of_disj hdisj.symm (by simp [Op.outputs])
      exact ⟨r2_V_subset N (Op.rnew S t) ha, r2_V_subset N (Op.rnew S t) hb,
        free_of_fresh hl hl'⟩
  | rnew S' t' =>
      obtain ⟨hS', hne', ht'⟩ := h2
      have ht'' : t' ∉ (Op.rnew S t).outputs := notMem_outputs_of_disj hdisj.symm (by simp [Op.outputs])
      exact ⟨IsSub_mono hWF hv1 hS', hne', free_of_fresh ht' ht''⟩
  | reuse S' t' =>
      obtain ⟨hS', hne', ht'V, ht'ne, hnotin, hcl⟩ := h2
      have ht't : t' ≠ t := fun h => ht.1 (h ▸ ht'V)
      refine ⟨IsSub_mono hWF hv1 hS', hne', r2_V_subset N (Op.rnew S t) ht'V, ?_, ?_, ?_⟩
      · rw [Op.net, iota_addRnew_of_mem ht't]; exact ht'ne
      · rw [Op.net, iota_addRnew_of_mem ht't]; exact hnotin
      · intro h
        rw [Op.net] at h
        exact hcl ((cl_after_rnew hWF hv1 hS' t').1 (by simpa [Op.net] using h))

lemma valid_reuse_after_reuse {N : Net Name} (hWF : WF N) {S : Sub Name} {t : Name}
    {S0 : Sub Name} {t0 : Name}
    (h1 : (Op.reuse S t).Valid N) (h2 : (Op.reuse S0 t0).Valid N)
    (hne : ¬ (S = S0 ∧ t = t0)) (hblk : ¬ (cl N S0 t ∧ cl N S t0)) :
    (Op.reuse S t).Valid ((Op.reuse S0 t0).net N) := by
  obtain ⟨hS, hneS, htV, htne, hnotin, hcl⟩ := h1
  have hv2 : (Op.reuse S0 t0).Valid N := h2
  refine ⟨IsSub_mono hWF hv2 hS, hneS, r2_V_subset N (Op.reuse S0 t0) htV, ?_, ?_, ?_⟩
  · -- iota t ≠ ∅
    rcases iota_after_at_V hv2 htV with h | ⟨S0', hop, hi⟩
    · rw [h]; exact htne
    · have hEq := Op.reuse.inj hop
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hi]
      exact Finset.ne_empty_of_mem (Finset.mem_insert_self _ _)
  · -- S ∉ iota t
    rcases iota_after_at_V hv2 htV with h | ⟨S0', hop, hi⟩
    · rw [h]; exact hnotin
    · have hEq := Op.reuse.inj hop
      obtain ⟨rfl, rfl⟩ := hEq
      rw [hi, Finset.mem_insert]
      rintro (hSeq | hmem)
      · exact hne ⟨hSeq, rfl⟩
      · exact hnotin hmem
  · -- ¬ cl
    intro h
    rw [cl_after_reuse hWF hv2 hS t] at h
    rcases h with h1' | ⟨h1a, h1b⟩
    · exact hcl h1'
    · exact hblk ⟨h1b, h1a⟩

lemma addRnew_addRreuse_comm (N : Net Name) (S S' : Sub Name) (t t' : Name) (h : t ≠ t') :
    addRnew (addRreuse N S t) S' t' = addRreuse (addRnew N S' t') S t := by
  simp only [addRnew, addRreuse]
  congr 1
  funext x
  simp only [Function.update_apply]
  by_cases hxt : x = t <;> by_cases hxt' : x = t' <;> simp_all

/-! `Blocked` is defined in `Spec.lean`. -/

lemma mem_dx_outputs' {x a b d z : Name} :
    z ∈ (Op.dx x a b d).outputs ↔ z = a ∨ z = b ∨ z = d := by
  simp only [Op.outputs, Finset.mem_insert, Finset.mem_singleton]

lemma mem_rnew_outputs' {S : Sub Name} {t z : Name} :
    z ∈ (Op.rnew S t).outputs ↔ z = t := by simp [Op.outputs]

lemma mem_lnk_outputs' {a b l z : Name} :
    z ∈ (Op.lnk a b l).outputs ↔ z = l := by simp [Op.outputs]

lemma reuse_notMem (S : Sub Name) (t z : Name) : z ∉ (Op.reuse S t).outputs := by
  simp [Op.outputs]

lemma ddx {x a b d x' a' b' d' : Name}
    (h : Disjoint (Op.dx x a b d).outputs (Op.dx x' a' b' d').outputs) :
    d ≠ d' ∧ a ≠ a' ∧ b ≠ a' ∧ a ≠ b' ∧ b ≠ b' := by
  have key : ∀ z, z ∈ (Op.dx x a b d).outputs → z ∈ (Op.dx x' a' b' d').outputs → False :=
    fun z h1 h2 => Finset.disjoint_left.mp h h1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hh; exact key d (mem_dx_outputs'.2 (Or.inr (Or.inr rfl)))
      (mem_dx_outputs'.2 (Or.inr (Or.inr (by rw [hh]))))
  · intro hh; exact key a (mem_dx_outputs'.2 (Or.inl rfl)) (mem_dx_outputs'.2 (Or.inl (by rw [hh])))
  · intro hh; exact key b (mem_dx_outputs'.2 (Or.inr (Or.inl rfl))) (mem_dx_outputs'.2 (Or.inl (by rw [hh])))
  · intro hh; exact key a (mem_dx_outputs'.2 (Or.inl rfl)) (mem_dx_outputs'.2 (Or.inr (Or.inl (by rw [hh]))))
  · intro hh; exact key b (mem_dx_outputs'.2 (Or.inr (Or.inl rfl))) (mem_dx_outputs'.2 (Or.inr (Or.inl (by rw [hh]))))

lemma dll {a b l a' b' l' : Name}
    (h : Disjoint (Op.lnk a b l).outputs (Op.lnk a' b' l').outputs) : l ≠ l' := by
  intro hh
  exact Finset.disjoint_left.mp h (mem_lnk_outputs'.2 rfl) (mem_lnk_outputs'.2 (by rw [hh]))

lemma drr {S S' : Sub Name} {t t' : Name}
    (h : Disjoint (Op.rnew S t).outputs (Op.rnew S' t').outputs) : t ≠ t' := by
  intro hh
  exact Finset.disjoint_left.mp h (mem_rnew_outputs'.2 rfl) (mem_rnew_outputs'.2 (by rw [hh]))

lemma ddxrnew {x a b d : Name} {S' : Sub Name} {t' : Name}
    (h : Disjoint (Op.dx x a b d).outputs (Op.rnew S' t').outputs) : a ≠ t' ∧ b ≠ t' := by
  have key : ∀ z, z ∈ (Op.dx x a b d).outputs → z ∈ (Op.rnew S' t').outputs → False :=
    fun z h1 h2 => Finset.disjoint_left.mp h h1 h2
  exact ⟨fun hh => key a (mem_dx_outputs'.2 (Or.inl rfl)) (mem_rnew_outputs'.2 (by rw [hh])),
    fun hh => key b (mem_dx_outputs'.2 (Or.inr (Or.inl rfl))) (mem_rnew_outputs'.2 (by rw [hh]))⟩

/-! `notD1` is defined in `Spec.lean`. -/

lemma notD1_dx {x a b d : Name} : notD1 (Op.dx x a b d) := by intro _ _ _ h; cases h
lemma notD1_lnk {a b l : Name} : notD1 (Op.lnk a b l) := by intro _ _ _ h; cases h
lemma notD1_rnew {S : Sub Name} {t : Name} : notD1 (Op.rnew S t) := by intro _ _ _ h; cases h
lemma notD1_reuse {S : Sub Name} {t : Name} : notD1 (Op.reuse S t) := by intro _ _ _ h; cases h

lemma blocked_symm {N : Net Name} {op1 op2 : Op Name} (h : Blocked N op1 op2) :
    Blocked N op2 op1 := by
  obtain ⟨S, S', t, t', h1, h2, hc1, hc2⟩ := h
  exact ⟨S', S, t', t, h2, h1, hc2, hc1⟩

lemma valid_after_of_non_d1 {N : Net Name} (hWF : WF N) {op1 op2 : Op Name}
    (h1 : op1.Valid N) (h2 : op2.Valid N)
    (hnd : notD1 op1) (hneq : op1 ≠ op2)
    (hdisj : Disjoint op1.outputs op2.outputs)
    (hnb : ¬ Blocked N op1 op2) : op1.Valid (op2.net N) := by
  cases op1 with
  | d1 a b d => exact absurd rfl (hnd a b d)
  | dx x a b d =>
      obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h1
      refine ⟨r2_V_subset N op2 hx, free_of_fresh ha ?_, free_of_fresh hb ?_,
        free_of_fresh hd ?_, hab, hda, hdb⟩
      · exact fun hm => Finset.disjoint_left.mp hdisj (by simp [Op.outputs]) hm
      · exact fun hm => Finset.disjoint_left.mp hdisj (by simp [Op.outputs]) hm
      · exact fun hm => Finset.disjoint_left.mp hdisj (by simp [Op.outputs]) hm
  | lnk a b l =>
      obtain ⟨ha, hb, hl⟩ := h1
      exact ⟨r2_V_subset N op2 ha, r2_V_subset N op2 hb,
        free_of_fresh hl (fun hm => Finset.disjoint_left.mp hdisj (by simp [Op.outputs]) hm)⟩
  | rnew S t =>
      obtain ⟨hS, hne, ht⟩ := h1
      exact ⟨IsSub_mono hWF h2 hS, hne,
        free_of_fresh ht (fun hm => Finset.disjoint_left.mp hdisj (by simp [Op.outputs]) hm)⟩
  | reuse S t =>
      obtain ⟨hS, hneS, htV, htne, hnotin, hcl⟩ := h1
      cases op2 with
      | d1 a b d =>
          obtain ⟨hV, _, _, _, _, _, _⟩ := h2
          exfalso; rw [hV] at htV; exact Finset.notMem_empty t htV
      | dx x a b d =>
          obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h2
          have hat : a ≠ t := fun h => ha.1 (h ▸ htV)
          have hbt : b ≠ t := fun h => hb.1 (h ▸ htV)
          have hv2 : (Op.dx x a b d).Valid N := ⟨hx, ha, hb, hd, hab, hda, hdb⟩
          refine ⟨IsSub_mono hWF hv2 hS, hneS, r2_V_subset N (Op.dx x a b d) htV, ?_, ?_, ?_⟩
          · rw [Op.net, iota_addD_of_mem hat hbt]; exact htne
          · rw [Op.net, iota_addD_of_mem hat hbt]; exact hnotin
          · intro h
            rw [Op.net] at h
            exact hcl ((cl_addD hWF ha hb hab S t).1 h)
      | lnk a b l =>
          obtain ⟨hp, hq, hl⟩ := h2
          have hv2 : (Op.lnk a b l).Valid N := ⟨hp, hq, hl⟩
          refine ⟨IsSub_mono hWF hv2 hS, hneS, r2_V_subset N (Op.lnk a b l) htV, ?_, ?_, ?_⟩
          · rw [Op.net, iota_addL]; exact htne
          · rw [Op.net, iota_addL]; exact hnotin
          · rw [Op.net, cl_addL]; exact hcl
      | rnew S0 t0 =>
          obtain ⟨hS0, hne0, ht0⟩ := h2
          have htt0 : t ≠ t0 := fun h => ht0.1 (h ▸ htV)
          have hv2 : (Op.rnew S0 t0).Valid N := ⟨hS0, hne0, ht0⟩
          refine ⟨IsSub_mono hWF hv2 hS, hneS, r2_V_subset N (Op.rnew S0 t0) htV, ?_, ?_, ?_⟩
          · rw [Op.net, iota_addRnew_of_mem htt0]; exact htne
          · rw [Op.net, iota_addRnew_of_mem htt0]; exact hnotin
          · intro h
            rw [Op.net] at h
            exact hcl ((cl_after_rnew hWF hv2 hS t).1 h)
      | reuse S0 t0 =>
          obtain ⟨hS0, hne0, ht0V, ht00, hnotin0, hcl0⟩ := h2
          have hst : ¬ (S = S0 ∧ t = t0) := by
            rintro ⟨rfl, rfl⟩
            exact hneq rfl
          exact valid_reuse_after_reuse hWF ⟨hS, hneS, htV, htne, hnotin, hcl⟩
            ⟨hS0, hne0, ht0V, ht00, hnotin0, hcl0⟩ hst
            (fun hbl => hnb ⟨S, S0, t, t0, rfl, rfl, hbl.1, hbl.2⟩)

lemma hnd2_of {N : Net Name} (hWF : WF N) {op1 op2 : Op Name}
    (h1 : op1.Valid N) (h2 : op2.Valid N) (hnd : ∀ a b d, op1 ≠ Op.d1 a b d) :
    ∀ a b d, op2 ≠ Op.d1 a b d := by
  intro a b d hd1
  have hV : N.V = ∅ := by
    have h := h2
    rw [hd1] at h
    exact h.1
  obtain ⟨a', b', d', hop⟩ := valid_d1_only hWF hV h1
  exact hnd a' b' d' hop

lemma comm_aux {N : Net Name} (hWF : WF N) {op1 op2 : Op Name}
    (h1 : op1.Valid N) (h2 : op2.Valid N)
    (hnd : ∀ a b d, op1 ≠ Op.d1 a b d) (hneq : op1 ≠ op2)
    (hdisj : Disjoint op1.outputs op2.outputs)
    (hnb : ¬ Blocked N op1 op2) :
    op2.Valid (op1.net N) ∧
      op1.Valid (op2.net N) ∧
      op2.net (op1.net N) = op1.net (op2.net N) := by
  have h1' : op1.Valid (op2.net N) :=
    valid_after_of_non_d1 hWF h1 h2 hnd hneq hdisj hnb
  have hnd2 : ∀ a b d, op2 ≠ Op.d1 a b d := hnd2_of hWF h1 h2 hnd
  have hnb' : ¬ Blocked N op2 op1 := fun h => hnb (blocked_symm h)
  have h2' : op2.Valid (op1.net N) :=
    valid_after_of_non_d1 hWF h2 h1 hnd2 hneq.symm hdisj.symm hnb'
  refine ⟨h2', h1', ?_⟩
  cases op1 with
  | d1 a b d => exact absurd rfl (hnd _ _ _)
  | dx x a b d =>
      cases op2 with
      | d1 a' b' d' => exact absurd rfl (hnd2 _ _ _)
      | dx x' a' b' d' =>
          have hh := ddx hdisj
          simp only [Op.net]
          exact addD_addD_comm N a b d a' b' d' hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
      | lnk a' b' l' =>
          simp only [Op.net]; exact addL_addD_comm N a b d a' b' l'
      | rnew S' t' =>
          obtain ⟨hat, hbt⟩ := ddxrnew hdisj
          simp only [Op.net]; exact addRnew_addD_comm N a b d S' t' hat hbt
      | reuse S' t' =>
          obtain ⟨hx, ha, hb, hd, hab, hda, hdb⟩ := h1
          obtain ⟨hS', _, ht'V, _, _, _⟩ := h2
          have hat : a ≠ t' := fun h => ha.1 (h ▸ ht'V)
          have hbt : b ≠ t' := fun h => hb.1 (h ▸ ht'V)
          simp only [Op.net]; exact addRreuse_addD_comm N a b d S' t' hat hbt
  | lnk a b l =>
      cases op2 with
      | d1 a' b' d' => exact absurd rfl (hnd2 _ _ _)
      | dx x' a' b' d' =>
          simp only [Op.net]; exact (addL_addD_comm N a' b' d' a b l).symm
      | lnk a' b' l' =>
          simp only [Op.net]; exact addL_addL_comm N a b a' b' l l' (dll hdisj)
      | rnew S' t' =>
          simp only [Op.net]; exact (addL_addRnew_comm N a b l S' t').symm
      | reuse S' t' =>
          simp only [Op.net]; exact (addL_addRreuse_comm N a b l S' t').symm
  | rnew S t =>
      cases op2 with
      | d1 a' b' d' => exact absurd rfl (hnd2 _ _ _)
      | dx x' a' b' d' =>
          obtain ⟨hat, hbt⟩ := ddxrnew hdisj.symm
          simp only [Op.net]; exact (addRnew_addD_comm N a' b' d' S t hat hbt).symm
      | lnk a' b' l' =>
          simp only [Op.net]; exact (addL_addRnew_comm N a' b' l' S t).symm
      | rnew S' t' =>
          simp only [Op.net]; exact addRnew_addRnew_comm N S S' t t' (drr hdisj)
      | reuse S' t' =>
          obtain ⟨hS, _, ht⟩ := h1
          obtain ⟨_, _, ht'V, _, _, _⟩ := h2
          have htt : t' ≠ t := fun h => ht.1 (h ▸ ht'V)
          simp only [Op.net]; exact addRreuse_addRnew_comm N S S' t t' htt
  | reuse S t =>
      cases op2 with
      | d1 a' b' d' => exact absurd rfl (hnd2 _ _ _)
      | dx x' a' b' d' =>
          obtain ⟨hS, _, htV, _, _, _⟩ := h1
          obtain ⟨_, ha', hb', _, _, _, _⟩ := h2
          have hat : a' ≠ t := fun h => ha'.1 (h ▸ htV)
          have hbt : b' ≠ t := fun h => hb'.1 (h ▸ htV)
          simp only [Op.net]; exact (addRreuse_addD_comm N a' b' d' S t hat hbt).symm
      | lnk a' b' l' =>
          simp only [Op.net]; exact (addL_addRreuse_comm N a' b' l' S t).symm
      | rnew S' t' =>
          obtain ⟨_, _, ht⟩ := h2
          obtain ⟨_, _, htV, _, _, _⟩ := h1
          have htt : t ≠ t' := fun h => ht.1 (h ▸ htV)
          simp only [Op.net]; exact addRnew_addRreuse_comm N S S' t t' htt
      | reuse S' t' =>
          by_cases htt : t' = t
          · simp only [Op.net]; rw [htt]; exact addRreuse_addRreuse_same N S S' t
          · simp only [Op.net]; exact addRreuse_addRreuse_comm N S S' t t' htt

lemma blocked_iff_reuse' {N : Net Name} {S S' : Sub Name} {t t' : Name} :
    Blocked N (Op.reuse S t) (Op.reuse S' t') ↔ cl N S' t ∧ cl N S t' := by
  constructor
  · rintro ⟨S1, S2, t1, t2, h1, h2, hc1, hc2⟩
    obtain ⟨rfl, rfl⟩ := Op.reuse.inj h1
    obtain ⟨rfl, rfl⟩ := Op.reuse.inj h2
    exact ⟨hc1, hc2⟩
  · intro h; exact ⟨S, S', t, t', rfl, rfl, h.1, h.2⟩

lemma reuse_blocked_invalid' {N : Net Name} {S : Sub Name} {t : Name}
    {S' : Sub Name} {t' : Name} (hc : cl N S' t ∧ cl N S t') :
    ¬ (Op.reuse S' t').Valid ((Op.reuse S t).net N) ∧
      ¬ (Op.reuse S t).Valid ((Op.reuse S' t').net N) := by
  constructor
  · intro hv
    obtain ⟨hS, hneS, htV, htne, hnotin, hcl⟩ := hv
    have hcl' : cl ((Op.reuse S t).net N) S' t' := by
      rw [Op.net]
      exact (cl_addRreuse_iff' (N := N) (S0 := S) (t0 := t) (S := S') t').2
        (Or.inr ⟨hc.1, hc.2⟩)
    exact hcl hcl'
  · intro hv
    obtain ⟨hS, hneS, htV, htne, hnotin, hcl⟩ := hv
    have hcl' : cl ((Op.reuse S' t').net N) S t := by
      rw [Op.net]
      exact (cl_addRreuse_iff' (N := N) (S0 := S') (t0 := t') (S := S) t).2
        (Or.inr ⟨hc.2, hc.1⟩)
    exact hcl hcl'

/-- **R2: commutation.**  Two distinct valid instances with disjoint outputs,
excluding `D₁`, either form a blocked pair of attachments (then either first
step invalidates the other) or commute: both orders are valid and give the
same result. -/
theorem r2_commute {N : Net Name} (hWF : WF N) {op1 op2 : Op Name}
    (h1 : op1.Valid N) (h2 : op2.Valid N)
    (hnd1 : ∀ a b d, op1 ≠ Op.d1 a b d)
    (hnd2 : ∀ a b d, op2 ≠ Op.d1 a b d)
    (hneq : op1 ≠ op2)
    (hdisj : Disjoint op1.outputs op2.outputs) :
    (Blocked N op1 op2 ∧ ¬ (op2.Valid (op1.net N)) ∧ ¬ (op1.Valid (op2.net N))) ∨
    (¬ Blocked N op1 op2 ∧ op2.Valid (op1.net N) ∧ op1.Valid (op2.net N) ∧
      op2.net (op1.net N) = op1.net (op2.net N)) := by
  by_cases hb : Blocked N op1 op2
  · left
    obtain ⟨S, S', t, t', rfl, rfl, hc1, hc2⟩ := hb
    exact ⟨⟨S, S', t, t', rfl, rfl, hc1, hc2⟩,
      (reuse_blocked_invalid' ⟨hc1, hc2⟩).1, (reuse_blocked_invalid' ⟨hc1, hc2⟩).2⟩
  · right
    exact ⟨hb, comm_aux hWF h1 h2 hnd1 hneq hdisj hb⟩

/-! ### Isomorphisms: relabeling along a bijection of names -/


/-! `relabel` is defined in `Spec.lean`. -/

@[simp] lemma relabel_V (e : Name ≃ Name) (N : Net Name) :
    (relabel e N).V = N.V.image e := rfl
@[simp] lemma relabel_ED (e : Name ≃ Name) (N : Net Name) :
    (relabel e N).ED = N.ED.image e := rfl
@[simp] lemma relabel_EL (e : Name ≃ Name) (N : Net Name) :
    (relabel e N).EL = N.EL.image e := rfl
@[simp] lemma relabel_endD (e : Name ≃ Name) (N : Net Name) (d : Name) :
    (relabel e N).endD d = (N.endD (e.symm d)).image e := rfl
@[simp] lemma relabel_endL (e : Name ≃ Name) (N : Net Name) (d : Name) :
    (relabel e N).endL d = (N.endL (e.symm d)).map e := rfl
@[simp] lemma relabel_iota (e : Name ≃ Name) (N : Net Name) (x : Name) :
    (relabel e N).iota x = (N.iota (e.symm x)).image (mapSub e) := rfl

lemma mapSub_symm_comp (e : Name ≃ Name) (S : Sub Name) :
    mapSub e.symm (mapSub e S) = S := by
  cases S with
  | mk t er =>
      simp only [mapSub, Finset.image_image]
      have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
      rw [h]; simp

lemma mapSub_comp_symm (e : Name ≃ Name) (S : Sub Name) :
    mapSub e (mapSub e.symm S) = S := by
  cases S with
  | mk t er =>
      simp only [mapSub, Finset.image_image]
      have h : (e ∘ e.symm : Name → Name) = id := funext (fun z => e.apply_symm_apply z)
      rw [h]; simp

lemma mem_V_relabel (e : Name ≃ Name) (N : Net Name) (x : Name) :
    x ∈ (relabel e N).V ↔ e.symm x ∈ N.V := by
  show x ∈ N.V.image e ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hEq⟩; rw [← hEq, e.symm_apply_apply]; exact hb
  · intro h; exact ⟨e.symm x, h, by simp⟩

lemma mem_ED_relabel (e : Name ≃ Name) (N : Net Name) (x : Name) :
    x ∈ (relabel e N).ED ↔ e.symm x ∈ N.ED := by
  show x ∈ N.ED.image e ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hEq⟩; rw [← hEq, e.symm_apply_apply]; exact hb
  · intro h; exact ⟨e.symm x, h, by simp⟩

lemma mem_EL_relabel (e : Name ≃ Name) (N : Net Name) (x : Name) :
    x ∈ (relabel e N).EL ↔ e.symm x ∈ N.EL := by
  show x ∈ N.EL.image e ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, hEq⟩; rw [← hEq, e.symm_apply_apply]; exact hb
  · intro h; exact ⟨e.symm x, h, by simp⟩

lemma fresh_relabel (e : Name ≃ Name) (N : Net Name) (a : Name) :
    Fresh (relabel e N) (e a) ↔ Fresh N a := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hmem
      exact h1 (Finset.mem_image.mpr ⟨a, hmem, rfl⟩)
    · intro hmem
      exact h2 (Finset.mem_image.mpr ⟨a, hmem, rfl⟩)
    · intro hmem
      exact h3 (Finset.mem_image.mpr ⟨a, hmem, rfl⟩)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hmem; exact h1 (by have h := (mem_V_relabel e N (e a)).mp hmem; simpa using h)
    · intro hmem; exact h2 (by have h := (mem_ED_relabel e N (e a)).mp hmem; simpa using h)
    · intro hmem; exact h3 (by have h := (mem_EL_relabel e N (e a)).mp hmem; simpa using h)

lemma relabel_addD (e : Name ≃ Name) (N : Net Name) (a b d : Name) :
    relabel e (addD N a b d) = addD (relabel e N) (e a) (e b) (e d) := by
  rw [Net.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (insert a (insert b N.V)).image e = insert (e a) (insert (e b) (N.V.image e))
    rw [Finset.image_insert, Finset.image_insert]
  · show (insert d N.ED).image e = insert (e d) (N.ED.image e)
    rw [Finset.image_insert]
  · rfl
  · funext x
    show ((Function.update N.endD d {a, b}) (e.symm x)).image e
      = Function.update (fun y => (N.endD (e.symm y)).image e) (e d) {e a, e b} x
    rw [Function.update_apply, Function.update_apply]
    by_cases hx : x = e d
    · have hs : e.symm x = d := by rw [hx]; simp
      rw [if_pos hs, if_pos hx]
      simp only [Finset.image_insert, Finset.image_singleton, Finset.image_empty]
    · have hs : e.symm x ≠ d := fun hh => hx (by rw [← hh]; simp)
      rw [if_neg hs, if_neg hx]
  · rfl
  · funext x
    show ((Function.update (Function.update N.iota a ∅) b ∅) (e.symm x)).image (mapSub e)
      = Function.update (Function.update (fun y => (N.iota (e.symm y)).image (mapSub e))
          (e a) ∅) (e b) ∅ x
    rw [Function.update_apply, Function.update_apply, Function.update_apply, Function.update_apply]
    by_cases hxb : x = e b
    · have hsb : e.symm x = b := by rw [hxb]; simp
      simp only [if_pos hsb, if_pos hxb, Finset.image_empty]
    · have hsb : e.symm x ≠ b := fun hh => hxb (by rw [← hh]; simp)
      rw [if_neg hsb, if_neg hxb]
      by_cases hxa : x = e a
      · have hsa : e.symm x = a := by rw [hxa]; simp
        rw [if_pos hsa, if_pos hxa]
        simp only [Finset.image_empty]
      · have hsa : e.symm x ≠ a := fun hh => hxa (by rw [← hh]; simp)
        rw [if_neg hsa, if_neg hxa]



lemma relabel_addL (e : Name ≃ Name) (N : Net Name) (a b l : Name) :
    relabel e (addL N a b l) = addL (relabel e N) (e a) (e b) (e l) := by
  rw [Net.mk.injEq]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · show (insert l N.EL).image e = insert (e l) (N.EL.image e)
    rw [Finset.image_insert]
  · funext x
    show (N.endD (e.symm x)).image e = (N.endD (e.symm x)).image e
    rfl
  · funext x
    show ((Function.update N.endL l {a, b}) (e.symm x)).map e
      = Function.update (fun y => (N.endL (e.symm y)).map e) (e l) ({e a, e b} : Multiset Name) x
    rw [Function.update_apply, Function.update_apply]
    by_cases hx : x = e l
    · have hs : e.symm x = l := by rw [hx]; simp
      rw [if_pos hs, if_pos hx]
      simp [Multiset.map_cons]
    · have hs : e.symm x ≠ l := fun hh => hx (by rw [← hh]; simp)
      rw [if_neg hs, if_neg hx]
  · rfl

lemma relabel_addRnew (e : Name ≃ Name) (N : Net Name) (S : Sub Name) (t : Name) :
    relabel e (addRnew N S t) = addRnew (relabel e N) (mapSub e S) (e t) := by
  rw [Net.mk.injEq]
  refine ⟨?_, rfl, rfl, ?_, rfl, ?_⟩
  · show (insert t N.V).image e = insert (e t) (N.V.image e)
    rw [Finset.image_insert]
  · funext x
    rfl
  · funext x
    show ((Function.update N.iota t {S}) (e.symm x)).image (mapSub e)
      = Function.update (fun y => (N.iota (e.symm y)).image (mapSub e)) (e t)
          ({mapSub e S} : Finset (Sub Name)) x
    rw [Function.update_apply, Function.update_apply]
    by_cases hx : x = e t
    · have hs : e.symm x = t := by rw [hx]; simp
      rw [if_pos hs, if_pos hx]
      simp
    · have hs : e.symm x ≠ t := fun hh => hx (by rw [← hh]; simp)
      rw [if_neg hs, if_neg hx]

lemma relabel_addRreuse (e : Name ≃ Name) (N : Net Name) (S : Sub Name) (t : Name) :
    relabel e (addRreuse N S t) = addRreuse (relabel e N) (mapSub e S) (e t) := by
  rw [Net.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_⟩
  · funext x
    rfl
  · funext x
    show ((Function.update N.iota t (insert S (N.iota t))) (e.symm x)).image (mapSub e)
      = Function.update (fun y => (N.iota (e.symm y)).image (mapSub e)) (e t)
          (insert (mapSub e S) ((fun y => (N.iota (e.symm y)).image (mapSub e)) (e t))) x
    rw [Function.update_apply, Function.update_apply]
    by_cases hx : x = e t
    · have hs : e.symm x = t := by rw [hx]; simp
      rw [if_pos hs, if_pos hx]
      simp [Finset.image_insert]
    · have hs : e.symm x ≠ t := fun hh => hx (by rw [← hh]; simp)
      rw [if_neg hs, if_neg hx]



lemma mem_relabel_fwd (e : Name ≃ Name) (N : Net Name) {y x : Name} (h : mem N y x) :
    mem (relabel e N) (e y) (e x) := by
  rcases h with ⟨S, hS, hy⟩
  refine ⟨mapSub e S, ?_, ?_⟩
  · show mapSub e S ∈ (N.iota (e.symm (e x))).image (mapSub e)
    rw [e.symm_apply_apply]
    exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
  · show e y ∈ S.terms.image e
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩

lemma reach_relabel_fwd (e : Name ≃ Name) (N : Net Name) {y x : Name} (h : Reach N y x) :
    Reach (relabel e N) (e y) (e x) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (mem_relabel_fwd e N hs)

lemma cl_relabel_fwd (e : Name ≃ Name) (N : Net Name) {S : Sub Name} {t : Name}
    (h : cl N S t) : cl (relabel e N) (mapSub e S) (e t) := by
  rcases h with ⟨w, hw, hr⟩
  refine ⟨e w, ?_, reach_relabel_fwd e N hr⟩
  show e w ∈ S.terms.image e
  exact Finset.mem_image.mpr ⟨w, hw, rfl⟩



lemma relabel_WF (e : Name ≃ Name) {N : Net Name} (hWF : WF N) : WF (relabel e N) where
  disj_V_ED := by
    show Disjoint (N.V.image e) (N.ED.image e)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp hWF.disj_V_ED ((mem_V_relabel e N x).mp hx) ((mem_ED_relabel e N x).mp hx')
  disj_V_EL := by
    show Disjoint (N.V.image e) (N.EL.image e)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp hWF.disj_V_EL ((mem_V_relabel e N x).mp hx) ((mem_EL_relabel e N x).mp hx')
  disj_ED_EL := by
    show Disjoint (N.ED.image e) (N.EL.image e)
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact Finset.disjoint_left.mp hWF.disj_ED_EL ((mem_ED_relabel e N x).mp hx) ((mem_EL_relabel e N x).mp hx')
  endD_card := by
    intro d hd
    show ((N.endD (e.symm d)).image e).card = 2
    rw [Finset.card_image_of_injective _ e.injective]
    exact hWF.endD_card _ ((mem_ED_relabel e N d).mp hd)
  endD_sub := by
    intro d hd x hx
    show x ∈ N.V.image e
    have hx' : x ∈ (N.endD (e.symm d)).image e := hx
    rw [Finset.mem_image] at hx'
    rcases hx' with ⟨y, hy, rfl⟩
    rw [Finset.mem_image]
    exact ⟨y, hWF.endD_sub _ ((mem_ED_relabel e N d).mp hd) hy, rfl⟩
  endL_card := by
    intro d hd
    show ((N.endL (e.symm d)).map e).card = 2
    rw [Multiset.card_map]
    exact hWF.endL_card _ ((mem_EL_relabel e N d).mp hd)
  endL_sub := by
    intro d hd x hx
    show x ∈ N.V.image e
    have hx' : x ∈ (N.endL (e.symm d)).map e := hx
    rw [Multiset.mem_map] at hx'
    rcases hx' with ⟨y, hy, rfl⟩
    rw [Finset.mem_image]
    exact ⟨y, hWF.endL_sub _ ((mem_EL_relabel e N d).mp hd) y hy, rfl⟩
  isSub := by
    intro x hx S hS
    have hx' : x ∈ N.V.image e := hx
    have hS' : S ∈ (N.iota (e.symm x)).image (mapSub e) := hS
    rw [Finset.mem_image] at hx' hS'
    rcases hx' with ⟨x0, hx0, rfl⟩
    rcases hS' with ⟨S0, hS0, rfl⟩
    have hS0' : S0 ∈ N.iota x0 := by simpa using hS0
    obtain ⟨ht, he, hD, hL⟩ := hWF.isSub x0 hx0 S0 hS0'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y hy
      show y ∈ N.V.image e
      have hy' : y ∈ S0.terms.image e := hy
      rw [Finset.mem_image] at hy'
      rcases hy' with ⟨z, hz, rfl⟩
      rw [Finset.mem_image]
      exact ⟨z, ht hz, rfl⟩
    · intro e' heS
      have heS' : e' ∈ S0.edges.image e := heS
      rw [Finset.mem_image] at heS'
      rcases heS' with ⟨e0, he0, rfl⟩
      show e e0 ∈ N.ED.image e ∪ N.EL.image e
      rcases Finset.mem_union.mp (he he0) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e0, h1, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e0, h2, rfl⟩)
    · intro e' heS he'
      have heS' : e' ∈ S0.edges.image e := heS
      rw [Finset.mem_image] at heS'
      rcases heS' with ⟨e0, he0, rfl⟩
      have he'' : e e0 ∈ N.ED.image e := he'
      rw [Finset.mem_image] at he''
      rcases he'' with ⟨e1, he1, hEq⟩
      have heq : e1 = e0 := e.injective hEq
      rw [heq] at he1
      intro y hy
      show y ∈ S0.terms.image e
      have hy' : y ∈ (N.endD e0).image e := by
        simpa [relabel] using hy
      rw [Finset.mem_image] at hy'
      rcases hy' with ⟨z, hz, rfl⟩
      exact Finset.mem_image.mpr ⟨z, hD e0 he0 he1 hz, rfl⟩
    · intro e' heS heL y hy
      have heS' : e' ∈ S0.edges.image e := heS
      rw [Finset.mem_image] at heS'
      rcases heS' with ⟨e0, he0, rfl⟩
      have heL' : e e0 ∈ N.EL.image e := heL
      rw [Finset.mem_image] at heL'
      rcases heL' with ⟨e1, he1, hEq⟩
      have heq : e1 = e0 := e.injective hEq
      rw [heq] at he1
      show y ∈ S0.terms.image e
      have hy' : y ∈ (N.endL e0).map e := by
        simpa [relabel] using hy
      rw [Multiset.mem_map] at hy'
      rcases hy' with ⟨z, hz, rfl⟩
      exact Finset.mem_image.mpr ⟨z, hL e0 he0 he1 z hz, rfl⟩
  iota_empty := by
    intro x hx
    show (N.iota (e.symm x)).image (mapSub e) = ∅
    have hx' : e.symm x ∉ N.V := by
      intro hmem
      exact hx ((mem_V_relabel e N x).mpr (by simpa using hmem))
    rw [hWF.iota_empty _ hx', Finset.image_empty]
  endD_empty := by
    intro d hd
    show (N.endD (e.symm d)).image e = ∅
    have hd' : e.symm d ∉ N.ED := by
      intro hmem
      exact hd ((mem_ED_relabel e N d).mpr (by simpa using hmem))
    rw [hWF.endD_empty _ hd', Finset.image_empty]
  endL_zero := by
    intro d hd
    show (N.endL (e.symm d)).map e = 0
    have hd' : e.symm d ∉ N.EL := by
      intro hmem
      exact hd ((mem_EL_relabel e N d).mpr (by simpa using hmem))
    rw [hWF.endL_zero _ hd', Multiset.map_zero]



lemma IsSub_mapSub (e : Name ≃ Name) {N : Net Name} {S : Sub Name} (h : IsSub N S) :
    IsSub (relabel e N) (mapSub e S) := by
  obtain ⟨ht, he', hD, hL⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    show y ∈ N.V.image e
    have hy' : y ∈ S.terms.image e := hy
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨z, hz, rfl⟩
    exact Finset.mem_image.mpr ⟨z, ht hz, rfl⟩
  · intro e0 he0
    have he0' : e0 ∈ S.edges.image e := he0
    rw [Finset.mem_image] at he0'
    rcases he0' with ⟨z, hz, rfl⟩
    show e z ∈ N.ED.image e ∪ N.EL.image e
    rcases Finset.mem_union.mp (he' hz) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z, h1, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, h2, rfl⟩)
  · intro e0 he0 he' y hy
    have he0' : e0 ∈ S.edges.image e := he0
    rw [Finset.mem_image] at he0'
    rcases he0' with ⟨z, hz, rfl⟩
    have hze : e z ∈ N.ED.image e := he'
    rw [Finset.mem_image] at hze
    rcases hze with ⟨z', hz', hEq⟩
    have hzz : z' = z := e.injective hEq
    rw [hzz] at hz'
    show y ∈ S.terms.image e
    have hy' : y ∈ (N.endD z).image e := by
      have h1 : y ∈ (relabel e N).endD (e z) := hy
      rwa [show (relabel e N).endD (e z) = (N.endD z).image e from by
        show (N.endD (e.symm (e z))).image e = _; rw [e.symm_apply_apply]] at h1
    rw [Finset.mem_image] at hy'
    rcases hy' with ⟨w, hw, rfl⟩
    exact Finset.mem_image.mpr ⟨w, hD z hz hz' hw, rfl⟩
  · intro e0 he0 heL y hy
    have he0' : e0 ∈ S.edges.image e := he0
    rw [Finset.mem_image] at he0'
    rcases he0' with ⟨z, hz, rfl⟩
    have hze : e z ∈ N.EL.image e := heL
    rw [Finset.mem_image] at hze
    rcases hze with ⟨z', hz', hEq⟩
    have hzz : z' = z := e.injective hEq
    rw [hzz] at hz'
    show y ∈ S.terms.image e
    have hy' : y ∈ (N.endL z).map e := by
      have h1 : y ∈ (relabel e N).endL (e z) := hy
      rwa [show (relabel e N).endL (e z) = (N.endL z).map e from by
        show (N.endL (e.symm (e z))).map e = _; rw [e.symm_apply_apply]] at h1
    rw [Multiset.mem_map] at hy'
    rcases hy' with ⟨w, hw, rfl⟩
    exact Finset.mem_image.mpr ⟨w, hL z hz hz' w hw, rfl⟩



/-- Backward direction of `cl` under relabel: `e.symm` maps the relabelled
`cl` to the original. -/
lemma mem_relabel_bwd (e : Name ≃ Name) (N : Net Name) {y x : Name}
    (h : mem (relabel e N) (e y) (e x)) : mem N y x := by
  rcases h with ⟨S, hS, hy⟩
  have hS' : S ∈ (N.iota (e.symm (e x))).image (mapSub e) := hS
  rw [e.symm_apply_apply, Finset.mem_image] at hS'
  rcases hS' with ⟨S0, hS0, rfl⟩
  refine ⟨S0, hS0, ?_⟩
  have hy' : e y ∈ S0.terms.image e := hy
  rw [Finset.mem_image] at hy'
  rcases hy' with ⟨z, hz, hEq⟩
  have hzy : z = y := e.injective hEq
  rwa [hzy] at hz

lemma mem_relabel_lift (e : Name ≃ Name) (N : Net Name) (y w : Name)
    (h : mem (relabel e N) (e y) w) : ∃ v, w = e v ∧ mem N y v := by
  rcases h with ⟨S, hS, hw⟩
  have hS' : S ∈ (N.iota (e.symm w)).image (mapSub e) := hS
  rw [Finset.mem_image] at hS'
  rcases hS' with ⟨S0, hS0, rfl⟩
  have hw' : e y ∈ S0.terms.image e := hw
  rw [Finset.mem_image] at hw'
  rcases hw' with ⟨v, hv, hEq⟩
  have hvy : v = y := e.injective hEq
  subst hvy
  exact ⟨e.symm w, by simp, S0, hS0, hv⟩

lemma reach_relabel_bwd (e : Name ≃ Name) (N : Net Name) {y x : Name}
    (h : Reach (relabel e N) (e y) (e x)) : Reach N y x := by
  have gen : ∀ {a b : Name}, Reach (relabel e N) (e a) b → ∃ b0, b = e b0 ∧ Reach N a b0 := by
    intro a b hab
    induction hab with
    | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
    | tail hbc hstep ih =>
        obtain ⟨b0, hb0, hr⟩ := ih
        subst hb0
        obtain ⟨v, hv, hlift⟩ := mem_relabel_lift e N b0 _ hstep
        exact ⟨v, hv, Relation.ReflTransGen.tail hr hlift⟩
  obtain ⟨b0, hb0, hr⟩ := gen h
  have hbx : b0 = x := (e.injective hb0).symm
  subst hbx
  exact hr

lemma cl_relabel_bwd (e : Name ≃ Name) (N : Net Name) {S : Sub Name} {t : Name}
    (h : cl (relabel e N) (mapSub e S) (e t)) : cl N S t := by
  rcases h with ⟨w, hw, hr⟩
  have hw' : w ∈ S.terms.image e := hw
  rw [Finset.mem_image] at hw'
  rcases hw' with ⟨z, hz, rfl⟩
  exact ⟨z, hz, reach_relabel_bwd e N hr⟩

lemma cl_relabel_iff (e : Name ≃ Name) (N : Net Name) {S : Sub Name} {t : Name} :
    cl (relabel e N) (mapSub e S) (e t) ↔ cl N S t :=
  ⟨cl_relabel_bwd e N, cl_relabel_fwd e N⟩



lemma relabel_step {M N : Net Name} (h : Step M N) (e : Name ≃ Name) :
    Step (relabel e M) (relabel e N) := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb =>
      have hV' : (relabel e M).V = ∅ := by
        rw [show (relabel e M).V = M.V.image e from rfl, hV]; simp
      have ha' : Fresh (relabel e M) (e a) := (fresh_relabel e M a).2 ha
      have hb' : Fresh (relabel e M) (e b) := (fresh_relabel e M b).2 hb
      have hd' : Fresh (relabel e M) (e d) := (fresh_relabel e M d).2 hd
      rw [relabel_addD e M a b d]
      exact Step.d1 (relabel e M) hV' (e a) (e b) (e d) ha' hb' hd'
        (fun h => hab (e.injective h)) (fun h => hda (e.injective h))
        (fun h => hdb (e.injective h))
  | d x hx a b d ha hb hd hab hda hdb =>
      have hx' : e x ∈ (relabel e M).V := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have ha' : Fresh (relabel e M) (e a) := (fresh_relabel e M a).2 ha
      have hb' : Fresh (relabel e M) (e b) := (fresh_relabel e M b).2 hb
      have hd' : Fresh (relabel e M) (e d) := (fresh_relabel e M d).2 hd
      rw [relabel_addD e M a b d]
      exact Step.d (relabel e M) (e x) hx' (e a) (e b) (e d) ha' hb' hd'
        (fun h => hab (e.injective h)) (fun h => hda (e.injective h))
        (fun h => hdb (e.injective h))
  | link a b ha hb l hl =>
      have ha' : e a ∈ (relabel e M).V := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hb' : e b ∈ (relabel e M).V := Finset.mem_image.mpr ⟨b, hb, rfl⟩
      have hl' : Fresh (relabel e M) (e l) := (fresh_relabel e M l).2 hl
      rw [relabel_addL e M a b l]
      exact Step.link (relabel e M) (e a) (e b) ha' hb' (e l) hl'
  | rNew S t hS hne ht =>
      have hS' : IsSub (relabel e M) (mapSub e S) := IsSub_mapSub e hS
      have hne' : (mapSub e S).edges.Nonempty := by
        rcases hne with ⟨e0, he0⟩
        exact ⟨e e0, show e e0 ∈ S.edges.image e from Finset.mem_image.mpr ⟨e0, he0, rfl⟩⟩
      have ht' : Fresh (relabel e M) (e t) := (fresh_relabel e M t).2 ht
      rw [relabel_addRnew e M S t]
      exact Step.rNew (relabel e M) (mapSub e S) (e t) hS' hne' ht'
  | rReuse S t hS hne tV tne hnotin hcl =>
      have tV' : e t ∈ (relabel e M).V := Finset.mem_image.mpr ⟨t, tV, rfl⟩
      have hS' : IsSub (relabel e M) (mapSub e S) := IsSub_mapSub e hS
      have hne' : (mapSub e S).edges.Nonempty := by
        rcases hne with ⟨e0, he0⟩
        exact ⟨e e0, show e e0 ∈ S.edges.image e from Finset.mem_image.mpr ⟨e0, he0, rfl⟩⟩
      have hneS : (relabel e M).iota (e t) ≠ ∅ := by
        intro h0
        apply tne
        have hcalc : (relabel e M).iota (e t) = (M.iota t).image (mapSub e) := by
          show (M.iota (e.symm (e t))).image (mapSub e) = _; rw [e.symm_apply_apply]
        rw [hcalc, Finset.image_eq_empty] at h0
        exact h0
      have hnotin' : mapSub e S ∉ (relabel e M).iota (e t) := by
        intro hmem
        apply hnotin
        have hcalc : (relabel e M).iota (e t) = (M.iota t).image (mapSub e) := by
          show (M.iota (e.symm (e t))).image (mapSub e) = _; rw [e.symm_apply_apply]
        rw [hcalc, Finset.mem_image] at hmem
        rcases hmem with ⟨S0, hS0, hEq⟩
        have hS0eq : S0 = S := by
          have h2 : mapSub e.symm (mapSub e S0) = mapSub e.symm (mapSub e S) := by rw [hEq]
          rwa [mapSub_symm_comp, mapSub_symm_comp] at h2
        rwa [hS0eq] at hS0
      have hcl' : ¬ cl (relabel e M) (mapSub e S) (e t) := by
        intro hc
        exact hcl (cl_relabel_bwd e M hc)
      rw [relabel_addRreuse e M S t]
      exact Step.rReuse (relabel e M) (mapSub e S) (e t) hS' hne' tV' hneS hnotin' hcl'



lemma relabel_emptyNet (e : Name ≃ Name) : relabel e (emptyNet Name) = emptyNet Name := by
  apply Net.ext (relabel_WF e (emptyNet_WF Name)) (emptyNet_WF Name)
  · show (∅ : Finset Name).image e = ∅; simp
  · show (∅ : Finset Name).image e = ∅; simp
  · show (∅ : Finset Name).image e = ∅; simp
  · intro d hd
    show ((emptyNet Name).endD (e.symm d)).image e = (emptyNet Name).endD d
    simp [emptyNet]
  · intro d hd
    show ((emptyNet Name).endL (e.symm d)).map e = (emptyNet Name).endL d
    simp [emptyNet]
  · intro x hx
    show ((emptyNet Name).iota (e.symm x)).image (mapSub e) = (emptyNet Name).iota x
    simp [emptyNet]

lemma reachable_relabel {N : Net Name} (h : Reachable N) (e : Name ≃ Name) :
    Reachable (relabel e N) := by
  unfold Reachable at h ⊢
  induction h with
  | refl =>
      rw [relabel_emptyNet]
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (relabel_step hs e)



lemma Emb_relabel_target (e : Name ≃ Name) {X N : Net Name} {f : Name → Name}
    (hf : Emb f X N) : Emb (e ∘ f) X (relabel e N) where
  inj := e.injective.comp hf.inj
  V_mem := fun x hx => Finset.mem_image.mpr ⟨f x, hf.V_mem x hx, rfl⟩
  ED_mem := fun x hx => Finset.mem_image.mpr ⟨f x, hf.ED_mem x hx, rfl⟩
  EL_mem := fun x hx => Finset.mem_image.mpr ⟨f x, hf.EL_mem x hx, rfl⟩
  endD_img := by
    intro e0 he0
    show (X.endD e0).image (e ∘ f) = (relabel e N).endD (e (f e0))
    rw [← Finset.image_image, hf.endD_img e0 he0, relabel_endD, e.symm_apply_apply]
  endL_img := by
    intro e0 he0
    show (X.endL e0).map (e ∘ f) = (relabel e N).endL (e (f e0))
    have hcomp : (X.endL e0).map (e ∘ f) = ((X.endL e0).map f).map e := by
      rw [Multiset.map_map]
    rw [hcomp, hf.endL_img e0 he0, relabel_endL, e.symm_apply_apply]
  iota_img := by
    intro x hx S hS
    show mapSub (e ∘ f) S ∈ (relabel e N).iota (e (f x))
    rw [relabel_iota, e.symm_apply_apply]
    have hm : mapSub (e ∘ f) S = mapSub e (mapSub f S) := by
      cases S with
      | mk t er => simp only [mapSub, Finset.image_image]
    rw [hm]
    exact Finset.mem_image.mpr ⟨mapSub f S, hf.iota_img x hx S hS, rfl⟩




lemma relabel_symm_relabel (e : Name ≃ Name) (N : Net Name) :
    relabel e.symm (relabel e N) = N := by
  rw [Net.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (N.V.image e).image e.symm = N.V
    rw [Finset.image_image]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h, Finset.image_id]
  · show (N.ED.image e).image e.symm = N.ED
    rw [Finset.image_image]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h, Finset.image_id]
  · show (N.EL.image e).image e.symm = N.EL
    rw [Finset.image_image]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h, Finset.image_id]
  · funext d
    show ((relabel e N).endD (e.symm.symm d)).image e.symm = N.endD d
    rw [Equiv.symm_symm]
    have h1 : (relabel e N).endD (e d) = (N.endD (e.symm (e d))).image e := rfl
    rw [h1, e.symm_apply_apply, Finset.image_image]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h, Finset.image_id]
  · funext d
    show ((relabel e N).endL (e.symm.symm d)).map e.symm = N.endL d
    rw [Equiv.symm_symm]
    have h1 : (relabel e N).endL (e d) = (N.endL (e.symm (e d))).map e := rfl
    rw [h1, e.symm_apply_apply, Multiset.map_map]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h]
    exact Multiset.map_id _
  · funext x
    show ((relabel e N).iota (e.symm.symm x)).image (mapSub e.symm) = N.iota x
    rw [Equiv.symm_symm]
    have h1 : (relabel e N).iota (e x) = (N.iota (e.symm (e x))).image (mapSub e) := rfl
    rw [h1, e.symm_apply_apply, Finset.image_image]
    have h : (mapSub e.symm ∘ mapSub e : Sub Name → Sub Name) = id :=
      funext (fun S => mapSub_symm_comp e S)
    rw [h, Finset.image_id]



lemma Emb_relabel_target_symm (e : Name ≃ Name) {X N : Net Name} {f : Name → Name}
    (hf : Emb f X (relabel e N)) : Emb (e.symm ∘ f) X N := by
  rcases hf with ⟨hinj, hV, hED, hEL, hD, hL, hI⟩
  refine ⟨e.symm.injective.comp hinj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h := hV x hx
    show e.symm (f x) ∈ N.V
    exact (mem_V_relabel e N (f x)).mp h
  · intro e0 he0
    have h := hED e0 he0
    show e.symm (f e0) ∈ N.ED
    exact (mem_ED_relabel e N (f e0)).mp h
  · intro e0 he0
    have h := hEL e0 he0
    show e.symm (f e0) ∈ N.EL
    exact (mem_EL_relabel e N (f e0)).mp h
  · intro e0 he0
    show (X.endD e0).image (e.symm ∘ f) = N.endD (e.symm (f e0))
    have hstep : (X.endD e0).image (e.symm ∘ f) = ((X.endD e0).image f).image e.symm := by
      rw [Finset.image_image]
    rw [hstep, hD e0 he0]
    show ((relabel e N).endD (f e0)).image e.symm = N.endD (e.symm (f e0))
    rw [relabel_endD]
    have h1 : ((N.endD (e.symm (f e0))).image e).image e.symm = N.endD (e.symm (f e0)) := by
      rw [Finset.image_image]
      have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
      rw [h, Finset.image_id]
    exact h1
  · intro e0 he0
    show (X.endL e0).map (e.symm ∘ f) = N.endL (e.symm (f e0))
    have hcomp : (X.endL e0).map (e.symm ∘ f) = ((X.endL e0).map f).map e.symm := by
      rw [Multiset.map_map]
    rw [hcomp, hL e0 he0]
    show ((relabel e N).endL (f e0)).map e.symm = N.endL (e.symm (f e0))
    rw [relabel_endL, Multiset.map_map]
    have h : (e.symm ∘ e : Name → Name) = id := funext (fun z => e.symm_apply_apply z)
    rw [h]
    exact Multiset.map_id _
  · intro x hx S hS
    have h := hI x hx S hS
    have hS' : mapSub f S ∈ (N.iota (e.symm (f x))).image (mapSub e) := h
    rw [Finset.mem_image] at hS'
    rcases hS' with ⟨S0, hS0, hEq⟩
    have hEq' : S0 = mapSub e.symm (mapSub f S) := by
      rw [← hEq]; exact (mapSub_symm_comp e S0).symm
    rw [hEq'] at hS0
    have hmm : mapSub (e.symm ∘ f) S = mapSub e.symm (mapSub f S) := by
      cases S with
      | mk t er => simp only [mapSub, Finset.image_image]
    rw [hmm]
    exact hS0

lemma Emb_relabel (e : Name ≃ Name) (N : Net Name) : Emb e N (relabel e N) where
  inj := e.injective
  V_mem := fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  ED_mem := fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  EL_mem := fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩
  endD_img := by
    intro e0 he0
    show (N.endD e0).image e = (relabel e N).endD (e e0)
    rw [relabel_endD, e.symm_apply_apply]
  endL_img := by
    intro e0 he0
    show (N.endL e0).map e = (relabel e N).endL (e e0)
    rw [relabel_endL, e.symm_apply_apply]
  iota_img := by
    intro x hx S hS
    rw [relabel_iota, e.symm_apply_apply]
    exact Finset.mem_image.mpr ⟨S, hS, rfl⟩

lemma embeds_relabel_iff (e : Name ≃ Name) (X N : Net Name) :
    Embeds X (relabel e N) ↔ Embeds X N := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨e.symm ∘ f, Emb_relabel_target_symm e hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨e ∘ f, hf.comp (Emb_relabel e N)⟩

/-! ### Invariances of the three conditions under relabeling -/

lemma relabel_refl (N : Net Name) : relabel (Equiv.refl Name) N = N := by
  rw [Net.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show N.V.image (Equiv.refl Name) = N.V; exact Finset.image_id
  · show N.ED.image (Equiv.refl Name) = N.ED; exact Finset.image_id
  · show N.EL.image (Equiv.refl Name) = N.EL; exact Finset.image_id
  · funext d; show (N.endD (Equiv.refl Name d)).image (Equiv.refl Name) = N.endD d
    exact Finset.image_id
  · funext d; show (N.endL (Equiv.refl Name d)).map (Equiv.refl Name) = N.endL d
    exact Multiset.map_id _
  · funext x; show (N.iota (Equiv.refl Name x)).image (mapSub (Equiv.refl Name)) = N.iota x
    ext S; simp [mapSub]

lemma diffDegree_relabel (e : Name ≃ Name) (N : Net Name) (x : Name) :
    diffDegree (relabel e N) (e x) = diffDegree N x := by
  unfold diffDegree
  rw [show (relabel e N).ED = N.ED.image e from rfl]
  have hfilt : (N.ED.image e).filter (fun d => decide (e x ∈ (relabel e N).endD d))
      = (N.ED.filter (fun d => decide (x ∈ N.endD d))).image e := by
    ext d
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hdimg, hdec⟩
      rw [Finset.mem_image] at hdimg
      rcases hdimg with ⟨d0, hd0, rfl⟩
      have hmem : e x ∈ (relabel e N).endD (e d0) := of_decide_eq_true hdec
      rw [relabel_endD, e.symm_apply_apply, Finset.mem_image] at hmem
      rcases hmem with ⟨y, hy, hEq⟩
      have hyx : y = x := e.injective hEq
      rw [Finset.mem_image]
      exact ⟨d0, Finset.mem_filter.mpr ⟨hd0, decide_eq_true (by simpa [hyx] using hy)⟩, rfl⟩
    · intro hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨d0, hd0, rfl⟩
      rw [Finset.mem_filter] at hd0
      refine ⟨Finset.mem_image.mpr ⟨d0, hd0.1, rfl⟩, ?_⟩
      have hmem : x ∈ N.endD d0 := of_decide_eq_true hd0.2
      rw [relabel_endD, e.symm_apply_apply]
      exact decide_eq_true (Finset.mem_image.mpr ⟨x, hmem, rfl⟩)
  rw [hfilt]
  exact Finset.card_image_of_injective _ e.injective

lemma iota_empty_relabel_iff (e : Name ≃ Name) (N : Net Name) (x : Name) :
    (relabel e N).iota x = ∅ ↔ N.iota (e.symm x) = ∅ := by
  constructor
  · intro h0; exact Finset.image_eq_empty.mp h0
  · intro h0; rw [relabel_iota, h0, Finset.image_empty]

lemma matching_relabel (e : Name ≃ Name) (N : Net Name) :
    Matching (relabel e N) ↔ Matching N := by
  constructor
  · intro hm x hxV
    have hxV' : e x ∈ (relabel e N).V := (mem_V_relabel e N (e x)).mpr (by simpa using hxV)
    have h := hm (e x) hxV'
    have hiota : (relabel e N).iota (e x) = ∅ ↔ N.iota x = ∅ := by
      rw [iota_empty_relabel_iff, e.symm_apply_apply]
    have hdeg : diffDegree (relabel e N) (e x) = diffDegree N x := diffDegree_relabel e N x
    rcases h with h1 | h2
    · left; exact ⟨hiota.mp h1.1, by rw [← hdeg]; exact h1.2⟩
    · right; exact ⟨fun h0 => h2.1 (hiota.mpr h0), by rw [← hdeg]; exact h2.2⟩
  · intro hm x hxV
    have hx : e.symm x ∈ N.V := (mem_V_relabel e N x).mp hxV
    have h := hm (e.symm x) hx
    have hiota : (relabel e N).iota x = ∅ ↔ N.iota (e.symm x) = ∅ := iota_empty_relabel_iff e N x
    have hdeg : diffDegree (relabel e N) x = diffDegree N (e.symm x) := by
      have h2 := diffDegree_relabel e N (e.symm x)
      rwa [e.apply_symm_apply] at h2
    rcases h with h1 | h2
    · left; exact ⟨hiota.mpr h1.1, by rw [hdeg]; exact h1.2⟩
    · right; exact ⟨fun h0 => h2.1 (hiota.mp h0), by rw [hdeg]; exact h2.2⟩










lemma ihe_relabel (e : Name ≃ Name) {N : Net Name} (hWF : WF N) :
    InternalsHaveEdges (relabel e N) ↔ InternalsHaveEdges N := by
  constructor
  · -- given IHE of relabel, prove IHE of N
    intro h x S hS
    have hxV : x ∈ N.V := by
      by_contra hx
      rw [hWF.iota_empty x hx] at hS
      exact Finset.notMem_empty _ hS
    have hx' : e x ∈ (relabel e N).V := Finset.mem_image.mpr ⟨x, hxV, rfl⟩
    have hS' : mapSub e S ∈ (relabel e N).iota (e x) := by
      show mapSub e S ∈ (N.iota (e.symm (e x))).image (mapSub e)
      rw [e.symm_apply_apply]
      exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
    obtain ⟨e0, he0⟩ := h (e x) (mapSub e S) hS'
    have he0' : e0 ∈ S.edges.image e := he0
    rw [Finset.mem_image] at he0'
    rcases he0' with ⟨e1, he1, _⟩
    exact ⟨e1, he1⟩
  · -- given IHE of N, prove IHE of relabel
    intro h x S hS
    have hS' : S ∈ (N.iota (e.symm x)).image (mapSub e) := hS
    rw [Finset.mem_image] at hS'
    rcases hS' with ⟨S0, hS0, rfl⟩
    obtain ⟨e0, he0⟩ : S0.edges.Nonempty := h (e.symm x) S0 hS0
    exact ⟨e e0, Finset.mem_image.mpr ⟨e0, he0, rfl⟩⟩



lemma reach1_relabel_bwd (e : Name ≃ Name) (N : Net Name) :
    ∀ {a b : Name}, Reach1 (relabel e N) (e a) (e b) → Reach1 N a b := by
  intro a b h
  have hle : (fun x y => mem (relabel e N) x y) ≤
      Function.onFun (fun x y => mem N x y) e.symm := by
    intro x y hxy
    have hxy' : mem (relabel e N) (e (e.symm x)) y := by rwa [e.apply_symm_apply]
    rcases mem_relabel_lift e N (e.symm x) y hxy' with ⟨v, hv, hmv⟩
    have hvy : v = e.symm y := by
      have h1 : e v = e (e.symm y) := by rw [hv, e.apply_symm_apply]
      exact e.injective h1
    rw [hvy] at hmv
    exact hmv
  have h2 := (Relation.TransGen.lift (p := fun x y => mem N x y) e.symm hle) (e a) (e b) h
  dsimp only [Function.onFun] at h2
  rw [e.symm_apply_apply, e.symm_apply_apply] at h2
  exact h2

lemma reach1_relabel_fwd (e : Name ≃ Name) (N : Net Name) :
    ∀ {a b : Name}, Reach1 N a b → Reach1 (relabel e N) (e a) (e b) := by
  intro a b h
  induction h with
  | single hm => exact Relation.TransGen.single (mem_relabel_fwd e N hm)
  | tail _ hm ih => exact Relation.TransGen.tail ih (mem_relabel_fwd e N hm)

lemma acyclic_relabel_iff (e : Name ≃ Name) {N : Net Name} :
    Acyclic (relabel e N) ↔ Acyclic N := by
  constructor
  · intro ha x hx
    exact ha (e x) (reach1_relabel_fwd e N hx)
  · intro ha x hx
    have h := reach1_relabel_bwd e N (a := e.symm x) (b := e.symm x) ?_
    · exact ha (e.symm x) h
    · have hxx : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have := hx
      rw [hxx] at this
      exact this



/-- **R1 in the isomorphism form.**  A well-formed network is isomorphic to a
constructible endpoint iff the three conditions hold. -/
lemma relabel_refl_of (N : Net Name) : relabel (Equiv.refl Name) N = N := by
  rw [Net.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show N.V.image (Equiv.refl Name) = N.V; exact Finset.image_id
  · show N.ED.image (Equiv.refl Name) = N.ED; exact Finset.image_id
  · show N.EL.image (Equiv.refl Name) = N.EL; exact Finset.image_id
  · funext d; show (N.endD (Equiv.refl Name d)).image (Equiv.refl Name) = N.endD d
    exact Finset.image_id
  · funext d; show (N.endL (Equiv.refl Name d)).map (Equiv.refl Name) = N.endL d
    exact Multiset.map_id _
  · funext x; show (N.iota (Equiv.refl Name x)).image (mapSub (Equiv.refl Name)) = N.iota x
    ext S; simp [mapSub]

/-- **R1 in the isomorphism form.**  A well-formed network is isomorphic to a
constructible endpoint iff the three conditions hold. -/
theorem constructible_iso (N : Net Name) (hN : WF N) :
    (Matching N ∧ InternalsHaveEdges N ∧ Acyclic N) ↔
      ∃ (M : Net Name) (e : Name ≃ Name), WF M ∧ Reachable M ∧ relabel e M = N := by
  constructor
  · intro h
    refine ⟨N, Equiv.refl Name, hN, (constructible_iff hN).mp h, ?_⟩
    exact relabel_refl_of N
  · rintro ⟨M, e, hM, hR, rfl⟩
    rcases reachable_conditions hR with ⟨_, hm, hi, ha⟩
    exact ⟨(matching_relabel e M).mpr hm, (ihe_relabel e hM).mpr hi, (acyclic_relabel_iff e).mpr ha⟩

/-! ### Concrete generating networks of the book (Chapter 4, Table 4-1 / Appendix A.7) -/

lemma d1Net_eq : d1Net = addD (emptyNet Nat) 0 1 2 := by
  rw [Net.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [d1Net, addD, emptyNet]
  · simp [d1Net, addD, emptyNet]
  · simp [d1Net, addD, emptyNet]
  · funext e
    show (if e = 2 then ({0, 1} : Finset Nat) else ∅) =
      Function.update (fun _ : Nat => (∅ : Finset Nat)) 2 {0, 1} e
    by_cases h : e = 2 <;> simp [Function.update_apply, h]
  · rfl
  · funext x
    show (fun _ : Nat => (∅ : Finset (Sub Nat))) x =
      Function.update (Function.update (fun _ : Nat => (∅ : Finset (Sub Nat))) 0 ∅) 1 ∅ x
    by_cases h0 : x = 0
    · subst h0; simp
    · by_cases h1 : x = 1
      · subst h1; simp [h0]
      · simp [Function.update_apply, h0, h1]

lemma d1Net_reachable : Reachable d1Net := by
  unfold Reachable
  refine Relation.ReflTransGen.single ?_
  rw [d1Net_eq]
  exact Step.d1 (emptyNet Nat) rfl 0 1 2
    ⟨by simp [emptyNet], by simp [emptyNet], by simp [emptyNet]⟩
    ⟨by simp [emptyNet], by simp [emptyNet], by simp [emptyNet]⟩
    ⟨by simp [emptyNet], by simp [emptyNet], by simp [emptyNet]⟩
    (by decide) (by decide) (by decide)

/-- 线：两项与其间的 L 边（有与无连成一条线，第 2 步）。 -/
def lineNet : Net Nat := addL d1Net 0 1 3
/-- 线作为子网络：两项 `0, 1` 与 L 边 `3`。 -/
def lineSub : Sub Nat := ⟨{0, 1}, {3}⟩

lemma lineNet_step : Step d1Net lineNet :=
  Step.link d1Net 0 1 (by simp [d1Net]) (by simp [d1Net]) 3
    ⟨by simp [d1Net], by simp [d1Net], by simp [d1Net]⟩

lemma lineNet_reachable : Reachable lineNet := by
  show Relation.ReflTransGen Step (emptyNet Nat) lineNet
  rw [show lineNet = addL d1Net 0 1 3 from rfl]
  exact Relation.ReflTransGen.tail (by
    show Relation.ReflTransGen Step (emptyNet Nat) d1Net
    exact d1Net_reachable) lineNet_step

lemma lineSub_isSub : IsSub lineNet lineSub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [lineSub, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [lineNet, addL, d1Net]
  · intro e he; simp only [lineSub, Finset.mem_singleton] at he; subst he
    simp [lineNet, addL, d1Net]
  · intro e he he'; simp only [lineSub, Finset.mem_singleton] at he; subst he
    simp [lineNet, addL, d1Net] at he'
  · intro e he heL x hx
    simp only [lineSub, Finset.mem_singleton] at he; subst he
    simp only [lineNet, addL, addL_endL, Function.update_self] at hx
    -- hx : x ∈ {0, 1} as Multiset (probably)
    exact hx



lemma lineSub_edges_nonempty : lineSub.edges.Nonempty := ⟨3, by simp [lineSub]⟩

/-- 轴：把线连同两端折成一项（`addRnew lineNet lineSub 4`，第 3 步）。 -/
def axisNet : Net Nat := addRnew lineNet lineSub 4

lemma axis_step : Step lineNet axisNet :=
  Step.rNew lineNet lineSub 4 lineSub_isSub lineSub_edges_nonempty
    ⟨by simp [lineNet, addL, d1Net], by simp [lineNet, addL, d1Net], by simp [lineNet, addL, d1Net]⟩

lemma axisNet_reachable : Reachable axisNet := by
  show Relation.ReflTransGen Step (emptyNet Nat) axisNet
  rw [show axisNet = addRnew lineNet lineSub 4 from rfl]
  exact Relation.ReflTransGen.tail (by
    show Relation.ReflTransGen Step (emptyNet Nat) lineNet
    exact lineNet_reachable) axis_step

/-- 轴上的位置：在轴这一项上按另一根据再划分（第 4 步）。 -/
def axisPosNet : Net Nat := addD axisNet 5 6 7

lemma axisPos_step : Step axisNet axisPosNet :=
  Step.d axisNet 4 (by simp [axisNet, addRnew, lineNet, addL, d1Net]) 5 6 7
    ⟨by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net]⟩
    ⟨by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net]⟩
    ⟨by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net],
      by simp [axisNet, addRnew, lineNet, addL, d1Net]⟩
    (by decide) (by decide) (by decide)

lemma axisPos_reachable : Reachable axisPosNet := by
  show Relation.ReflTransGen Step (emptyNet Nat) axisPosNet
  rw [show axisPosNet = addD axisNet 5 6 7 from rfl]
  exact Relation.ReflTransGen.tail (by
    show Relation.ReflTransGen Step (emptyNet Nat) axisNet
    exact axisNet_reachable) axisPos_step

/-- 各网络的 `energy` 恰等于表 4-1/A-2 给出的步数：
`D₁` 1 步、线 2 步、轴 3 步、轴上的位置 4 步。 -/
lemma energy_lineNet : energy lineNet = 2 := by decide
lemma energy_axisNet : energy axisNet = 3 := by decide
lemma energy_axisPosNet : energy axisPosNet = 4 := by decide



/-! ### 后继链（第 3 步起，约定二下计数 3） -/

/-- 数 1 即“有”那一侧：`d1Net` 的项 0。 -/
lemma num1_type : d1Net.V = {0, 1} := rfl

/-- 后继步骤：`σ(1)` 把 1 与自身相连（L 自环 5），再把自环线折成一项 6。 -/
def selfLoopNet : Net Nat := addL d1Net 0 0 5
lemma selfLoop_step : Step d1Net selfLoopNet :=
  Step.link d1Net 0 0 (by simp [d1Net]) (by simp [d1Net]) 5
    ⟨by simp [d1Net], by simp [d1Net], by simp [d1Net]⟩

def loopSub : Sub Nat := ⟨{0}, {5}⟩
lemma loopSub_isSub : IsSub selfLoopNet loopSub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [loopSub, Finset.mem_singleton] at hx
    subst hx; simp [selfLoopNet, addL, d1Net]
  · intro e he; simp only [loopSub, Finset.mem_singleton] at he; subst he
    simp [selfLoopNet, addL, d1Net]
  · intro e he he'; simp only [loopSub, Finset.mem_singleton] at he; subst he
    simp [selfLoopNet, addL, d1Net] at he'
  · intro e he heL x hx
    simp only [loopSub, Finset.mem_singleton] at he; subst he
    simp only [selfLoopNet, addL_endL, Function.update_self] at hx
    -- hx : x ∈ {0,0} multiset
    have : x = 0 := by
      rcases Multiset.mem_cons.mp hx with h | h
      · exact h
      · rw [Multiset.mem_singleton] at h; exact h
    simp [loopSub, this]

lemma loopSub_ne : loopSub.edges.Nonempty := ⟨5, by simp [loopSub]⟩

/-- 数 2：自环线折成一项 6（`D₁, L, R` 第 3 步）。 -/
def twoNet : Net Nat := addRnew selfLoopNet loopSub 6

lemma selfLoop_reachable_and_2 : Step selfLoopNet twoNet :=
  Step.rNew selfLoopNet loopSub 6 loopSub_isSub loopSub_ne
    ⟨by simp [selfLoopNet, addL, d1Net], by simp [selfLoopNet, addL, d1Net],
      by simp [selfLoopNet, addL, d1Net]⟩

/-! `Extends` is defined in `Spec.lean`. -/

lemma extends_refl (N : Net Name) : Extends N N := Relation.ReflTransGen.refl

lemma extends_trans {N M K : Net Name} (h1 : Extends N M) (h2 : Extends M K) : Extends N K :=
  Relation.ReflTransGen.trans h1 h2

lemma extends_single {N M : Net Name} (h : Step N M) : Extends N M :=
  Relation.ReflTransGen.single h

/-- 三步新名字集。 -/
lemma exists_three_fresh [Infinite Name] (F : Finset Name) :
    ∃ a b d : Name, a ∉ F ∧ b ∉ F ∧ d ∉ F ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset F
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a F)
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (insert a (insert b F))
  have hab : a ≠ b := fun h => hb (by rw [← h]; exact Finset.mem_insert_self _ _)
  have had : a ≠ d := fun h => hd (by rw [← h]; exact Finset.mem_insert_self _ _)
  have hbd : b ≠ d := fun h => hd (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  exact ⟨a, b, d, ha,
    fun h => hb (Finset.mem_insert_of_mem h),
    fun h => hd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)),
    hab, had, hbd⟩

/-- 任一网络都有不同于它的延伸（A.9 命题 7 (ii)）。 -/
lemma exists_proper_extension [Infinite Name] (N : Net Name) :
    ∃ N', Extends N N' ∧ N' ≠ N := by
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    exists_three_fresh (Name := Name) (N.V ∪ N.ED ∪ N.EL)
  have haV : a ∉ N.V := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have haE : a ∉ N.ED := fun h => ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have haL : a ∉ N.EL := fun h => ha (Finset.mem_union_right _ h)
  have hbV : b ∉ N.V := fun h => hb (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hbE : b ∉ N.ED := fun h => hb (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hbL : b ∉ N.EL := fun h => hb (Finset.mem_union_right _ h)
  have hdV : d ∉ N.V := fun h => hd (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hdE : d ∉ N.ED := fun h => hd (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hdL : d ∉ N.EL := fun h => hd (Finset.mem_union_right _ h)
  refine ⟨addD N a b d, Relation.ReflTransGen.single ?_, ?_⟩
  · by_cases hV : N.V = ∅
    · exact Step.d1 N hV a b d ⟨haV, haE, haL⟩ ⟨hbV, hbE, hbL⟩ ⟨hdV, hdE, hdL⟩ hab had.symm hbd.symm
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hV
      exact Step.d N x hx a b d ⟨haV, haE, haL⟩ ⟨hbV, hbE, hbL⟩ ⟨hdV, hdE, hdL⟩ hab had.symm hbd.symm
  · intro hEq
    have hmem : a ∈ (addD N a b d).V := by simp [addD]
    rw [hEq] at hmem
    exact haV hmem

lemma wf_of_extends {M N : Net Name} (hM : WF M) (h : Extends M N) : WF N := by
  unfold Extends at h
  induction h with
  | refl => exact hM
  | tail _ hs ih => exact WF_step ih hs

lemma reachable_of_extends {M N : Net Name} (hM : Reachable M) (h : Extends M N) :
    Reachable N := Relation.ReflTransGen.trans hM h

/-! ### Monotonicity of the network along steps and extensions -/

/-- Every step is an `Op` instance. -/
lemma step_to_op {M N : Net Name} (h : Step M N) :
    ∃ op : Op Name, op.Valid M ∧ N = op.net M := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb =>
      exact ⟨Op.d1 a b d, ⟨hV, ha, hb, hd, hab, hda, hdb⟩, rfl⟩
  | d x hx a b d ha hb hd hab hda hdb =>
      exact ⟨Op.dx x a b d, ⟨hx, ha, hb, hd, hab, hda, hdb⟩, rfl⟩
  | link a b ha hb l hl =>
      exact ⟨Op.lnk a b l, ⟨ha, hb, hl⟩, rfl⟩
  | rNew S t hS hne ht =>
      exact ⟨Op.rnew S t, ⟨hS, hne, ht⟩, rfl⟩
  | rReuse S t hS hne tV tne hnotin hcl =>
      exact ⟨Op.reuse S t, ⟨hS, hne, tV, tne, hnotin, hcl⟩, rfl⟩

lemma step_V_subset {M N : Net Name} (h : Step M N) : M.V ⊆ N.V := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb => exact subset_insert_insert a b M.V
  | d x hx a b d ha hb hd hab hda hdb => exact subset_insert_insert a b M.V
  | link a b ha hb l hl => exact Finset.Subset.refl M.V
  | rNew S t hS hne ht => exact Finset.subset_insert t M.V
  | rReuse S t hS hne tV tne hnotin hcl => exact Finset.Subset.refl M.V

lemma step_ED_subset {M N : Net Name} (h : Step M N) : M.ED ⊆ N.ED := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb => exact Finset.subset_insert d M.ED
  | d x hx a b d ha hb hd hab hda hdb => exact Finset.subset_insert d M.ED
  | link a b ha hb l hl => exact Finset.Subset.refl M.ED
  | rNew S t hS hne ht => exact Finset.Subset.refl M.ED
  | rReuse S t hS hne tV tne hnotin hcl => exact Finset.Subset.refl M.ED

lemma step_EL_subset {M N : Net Name} (h : Step M N) : M.EL ⊆ N.EL := by
  cases h with
  | d1 hV a b d ha hb hd hab hda hdb => exact Finset.Subset.refl M.EL
  | d x hx a b d ha hb hd hab hda hdb => exact Finset.Subset.refl M.EL
  | link a b ha hb l hl => exact Finset.subset_insert l M.EL
  | rNew S t hS hne ht => exact Finset.Subset.refl M.EL
  | rReuse S t hS hne tV tne hnotin hcl => exact Finset.Subset.refl M.EL

lemma step_iota_subset {M N : Net Name} (hWF : WF M) (h : Step M N) (x : Name) :
    M.iota x ⊆ N.iota x := by
  obtain ⟨op, hv, rfl⟩ := step_to_op h
  exact r2_iota_mono hWF hv x

lemma step_endD_old {M N : Net Name} (hWF : WF M) (h : Step M N) {e : Name} (he : e ∈ M.ED) :
    N.endD e = M.endD e := by
  obtain ⟨op, hv, rfl⟩ := step_to_op h
  exact endD_old_of_valid hWF hv he

/-- Each step preserves membership. -/
lemma step_mem_mono {M N : Net Name} (hWF : WF M) (h : Step M N) {y x : Name}
    (hm : mem M y x) : mem N y x := by
  obtain ⟨op, hv, rfl⟩ := step_to_op h
  exact r2_mem_old hWF hv hm

lemma extends_V_subset {M N : Net Name} (h : Extends M N) : M.V ⊆ N.V := by
  unfold Extends at h
  induction h with
  | refl => exact Finset.Subset.refl M.V
  | tail _ hs ih => exact ih.trans (step_V_subset hs)

lemma extends_ED_subset {M N : Net Name} (h : Extends M N) : M.ED ⊆ N.ED := by
  unfold Extends at h
  induction h with
  | refl => exact Finset.Subset.refl M.ED
  | tail _ hs ih => exact ih.trans (step_ED_subset hs)

lemma extends_EL_subset {M N : Net Name} (h : Extends M N) : M.EL ⊆ N.EL := by
  unfold Extends at h
  induction h with
  | refl => exact Finset.Subset.refl M.EL
  | tail _ hs ih => exact ih.trans (step_EL_subset hs)

lemma extends_iota_subset {M N : Net Name} (hWF : WF M) (h : Extends M N) (x : Name) :
    M.iota x ⊆ N.iota x := by
  unfold Extends at h
  -- do induction on h with a separate WF hypothesis
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail hsub hs ih =>
      exact ih.trans (step_iota_subset (by
        -- WF of intermediate
        exact wf_of_extends hWF (by exact hsub)) hs x)

/-! ### 刻度（第 5、6 步） -/

/-- 刻度旁的一格：连接轴上的两个位置（L，第 5 步）。 -/
def gridNet : Net Nat := addL axisPosNet 5 6 8

lemma grid_step : Step axisPosNet gridNet :=
  Step.link axisPosNet 5 6
    (by decide) (by decide) 8
    ⟨by decide, by decide, by decide⟩

/-- 一个格（位置 5、6 连同其间的差异边 7 与 L 边 8）。 -/
def gridSub : Sub Nat := ⟨{5, 6}, {7, 8}⟩

lemma gridSub_isSub : IsSub gridNet gridSub := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [gridSub, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> (show _ ∈ gridNet.V; decide)
  · intro e he; simp only [gridSub, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_left _ (by decide)
    · exact Finset.mem_union_right _ (by show (8 : Nat) ∈ gridNet.EL; decide)
  · intro e he he' x hx
    simp only [gridSub, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h7 | h8
    · subst h7
      -- e = 7 is a difference edge of axisPosNet (added by D last)
      have h7D : gridNet.endD 7 = {5, 6} := by decide
      rw [h7D] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [gridSub]
    · subst h8
      -- 8 not in gridNet.ED
      have : (8 : Nat) ∉ gridNet.ED := by decide
      exact absurd he' this
  · intro e he heL x hx
    simp only [gridSub, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h7 | h8
    · subst h7
      -- 7 not in gridNet.EL: axisNet.EL = {3} and addD/addRnew don't add EL
      have : (7 : Nat) ∉ gridNet.EL := by decide
      exact absurd heL this
    · subst h8
      have h8L : gridNet.endL 8 = ({5, 6} : Multiset Nat) := by
        simp [gridNet, addL, Function.update_self]
      rw [h8L] at hx
      have hx' : x ∈ ({5, 6} : Finset Nat) := hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl <;> simp [gridSub]

lemma gridSub_ne : gridSub.edges.Nonempty := ⟨7, by simp [gridSub]⟩

/-- 刻度单位：把一个格折成一项（R，第 6 步）。 -/
def tickNet : Net Nat := addRnew gridNet gridSub 9

lemma tick_step : Step gridNet tickNet :=
  Step.rNew gridNet gridSub 9 gridSub_isSub gridSub_ne
    ⟨by decide, by decide, by decide⟩

lemma energy_gridNet : energy gridNet = 5 := by decide
lemma energy_tickNet : energy tickNet = 6 := by decide

/-! ### A.9: proposition 8 (persistent facts, unfinal links) -/

/-- Extend `Extends` monotonicity through a chain. -/
lemma extends_ED_mem {M N : Net Name} (h : Extends M N) {e : Name} (he : e ∈ M.ED) :
    e ∈ N.ED := extends_ED_subset h he

lemma extends_EL_mem {M N : Net Name} (h : Extends M N) {e : Name} (he : e ∈ M.EL) :
    e ∈ N.EL := extends_EL_subset h he

lemma extends_V_mem {M N : Net Name} (h : Extends M N) {x : Name} (hx : x ∈ M.V) :
    x ∈ N.V := extends_V_subset h hx

lemma extends_endD_same {M N : Net Name} (hWF : WF M) (h : Extends M N) {e : Name}
    (he : e ∈ M.ED) : N.endD e = M.endD e := by
  unfold Extends at h
  induction h with
  | refl => rfl
  | @tail B C hsub hs ih =>
      have hmem : e ∈ B.ED := extends_ED_subset hsub he
      exact (step_endD_old (wf_of_extends hWF hsub) hs hmem).trans ih

/-- A link edge keeps its endpoints through one step. -/
lemma step_endL_old {M N : Net Name} (hWF : WF M) (h : Step M N) {e : Name} (he : e ∈ M.EL) :
    N.endL e = M.endL e := by
  obtain ⟨op, hv, rfl⟩ := step_to_op h
  exact endL_old_of_valid hWF hv he

/-- A link edge keeps its endpoints through every extension. -/
lemma extends_endL_same {M N : Net Name} (hWF : WF M) (h : Extends M N) {e : Name}
    (he : e ∈ M.EL) : N.endL e = M.endL e := by
  unfold Extends at h
  induction h with
  | refl => rfl
  | @tail B C hsub hs ih =>
      have hWB : WF B := wf_of_extends hWF hsub
      have heB : e ∈ B.EL := extends_EL_subset hsub he
      exact (step_endL_old hWB hs heB).trans ih



/-- A fresh name for `M` stays fresh unless it appears in `N`; in particular
adjoining a link `L(a,b)` with `a, b ∈ V` adds no vertices/edges of D kind. -/
lemma exists_link_between [Infinite Name] (M : Net Name) (x y : Name)
    (hx : x ∈ M.V) (hy : y ∈ M.V) :
    ∃ N : Net Name, Step M N ∧ N ≠ M ∧ ∀ e ∈ N.EL, e ∈ M.EL ∨ ∃ l, e = l ∧ N.EL = insert l M.EL := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (M.V ∪ M.ED ∪ M.EL)
  have hlV : l ∉ M.V := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hlE : l ∉ M.ED := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hlL : l ∉ M.EL := fun h => hl (Finset.mem_union_right _ h)
  refine ⟨addL M x y l, Step.link M x y hx hy l ⟨hlV, hlE, hlL⟩, ?_, ?_⟩
  · intro hEq
    have hmem : l ∈ (addL M x y l).EL := by simp [addL]
    rw [hEq] at hmem
    exact hlL hmem
  · intro e he
    have he' : e ∈ insert l M.EL := he
    rw [Finset.mem_insert] at he'
    rcases he' with hEq | hm
    · exact Or.inr ⟨l, hEq, rfl⟩
    · exact Or.inl hm



/-- A link `L(x, y)` can always be added in some extension: for any two terms
of a reachable network there is an extension with one more `L` edge between them. -/
lemma exists_extension_more_link [Infinite Name] {M : Net Name} (hM : WF M)
    {x y : Name} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    ∃ N : Net Name, Extends M N ∧ ∃ l, l ∉ M.EL ∧ l ∈ N.EL ∧ N.endL l = ({x, y} : Multiset Name) := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (M.V ∪ M.ED ∪ M.EL)
  have hlV : l ∉ M.V := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hlE : l ∉ M.ED := fun h => hl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hlL : l ∉ M.EL := fun h => hl (Finset.mem_union_right _ h)
  refine ⟨addL M x y l, Relation.ReflTransGen.single (Step.link M x y hx hy l ⟨hlV, hlE, hlL⟩), l, hlL, ?_, ?_⟩
  · show l ∈ insert l M.EL; simp
  · show Function.update M.endL l ({x, y} : Multiset Name) l = {x, y}; simp

/-- **Proposition 8 (ii) for reachable networks**: no finite network's list of
links between two terms is final. -/
theorem not_final_links [Infinite Name] {M : Net Name} (hM : WF M) (hR : Reachable M)
    {x y : Name} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    ∃ N : Net Name, Extends M N ∧ N ≠ M ∧
      ∃ l, l ∉ M.EL ∧ l ∈ N.EL ∧ N.endL l = ({x, y} : Multiset Name) := by
  obtain ⟨N, hExt, l, hlL, hlN, hendL⟩ := exists_extension_more_link hM hx hy
  refine ⟨N, hExt, ?_, l, hlL, hlN, hendL⟩
  intro hEq
  apply hlL
  rw [hEq] at hlN
  exact hlN


/-! # Appendix B: number-system extensions

Proofs of the claims in Appendix B: order types of `ℕ`, `ℤ`, `ℚ`, `ℝ`;
integer and rational constructions, density; irrationality of `√2` and
incompleteness of `ℚ`; Dedekind cuts and completeness; `ℂ` is not an ordered
field.  Definitions are in `Spec.lean`.
-/

/-! ## B.1 Order types -/

theorem nat_discrete : Discrete ℕ := by
  intro a _
  refine ⟨a + 1, Nat.lt_succ_self a, ?_⟩
  intro c hc
  exact Nat.le_of_lt_succ (by omega)

theorem int_discrete : Discrete ℤ := by
  intro a _
  refine ⟨a + 1, by omega, ?_⟩
  intro c hc
  omega

theorem nat_omega : (∃ m : ℕ, ∀ n : ℕ, m ≤ n) ∧ (∀ M : ℕ, ∃ n : ℕ, M < n) := by
  exact ⟨⟨0, fun n => Nat.zero_le n⟩, fun M => ⟨M + 1, Nat.lt_succ_self M⟩⟩

theorem int_no_endpoints : (∀ a : ℤ, ∃ b : ℤ, b < a) ∧ (∀ a : ℤ, ∃ b : ℤ, a < b) := by
  exact ⟨fun a => ⟨a - 1, by omega⟩, fun a => ⟨a + 1, by omega⟩⟩

theorem rat_dense_order :
    DenselyOrdered ℚ ∧ (∀ a : ℚ, ∃ b : ℚ, b < a) ∧ (∀ a : ℚ, ∃ b : ℚ, a < b) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro a; exact ⟨a - 1, by simp⟩
  · intro a; exact ⟨a + 1, by simp⟩

theorem real_complete_order :
    Complete ℝ ∧ DenselyOrdered ℝ ∧ (∀ a : ℝ, ∃ b : ℝ, b < a) ∧ (∀ a : ℝ, ∃ b : ℝ, a < b) := by
  refine ⟨?_, inferInstance, ?_, ?_⟩
  · intro s hne hb
    exact ⟨sSup s, Real.isLUB_sSup hne hb⟩
  · intro a; exact ⟨a - 1, by simp⟩
  · intro a; exact ⟨a + 1, by simp⟩

/-! ## B.2 Integer and rational constructions -/

theorem intRel_equivalence : Equivalence IntRel := by
  refine ⟨?_, ?_, ?_⟩
  · intro p; simp [IntRel]
  · intro p q h; simp only [IntRel] at h ⊢; omega
  · intro p q r h1 h2; simp only [IntRel] at h1 h2 ⊢; omega

theorem intRel_iff_sub (p q : ℕ × ℕ) :
    IntRel p q ↔ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2 := by
  simp only [IntRel]
  constructor <;> intro h <;> omega

theorem intRel_surj : ∀ k : ℤ, ∃ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = k := by
  intro k
  by_cases hk : 0 ≤ k
  · refine ⟨(k.toNat, 0), ?_⟩
    have h : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    simpa using h
  · refine ⟨(0, (-k).toNat), ?_⟩
    have h : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    omega

theorem intRel_zero_class (p : ℕ × ℕ) (a : ℕ) : IntRel p (a, a) ↔ p.1 = p.2 := by
  simp only [IntRel]
  constructor <;> intro h <;> omega

theorem ratRel_equiv :
    (∀ p : ℤ × ℤ, p.2 ≠ 0 → RatRel p p) ∧
    (∀ p q : ℤ × ℤ, RatRel p q → RatRel q p) ∧
    (∀ p q r : ℤ × ℤ, p.2 ≠ 0 → q.2 ≠ 0 → r.2 ≠ 0 →
      RatRel p q → RatRel q r → RatRel p r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _; simp [RatRel]
  · intro p q h; simp only [RatRel] at h ⊢; omega
  · intro p q r _ hq _ h1 h2
    simp only [RatRel] at h1 h2 ⊢
    have h3 : p.1 * r.2 * q.2 = r.1 * p.2 * q.2 := by
      calc p.1 * r.2 * q.2 = (p.1 * q.2) * r.2 := by ring
        _ = (q.1 * p.2) * r.2 := by rw [h1]
        _ = (q.1 * r.2) * p.2 := by ring
        _ = (r.1 * q.2) * p.2 := by rw [h2]
        _ = r.1 * p.2 * q.2 := by ring
    exact mul_right_cancel₀ hq h3

theorem ratRel_iff_div {p q : ℤ × ℤ} (hp : p.2 ≠ 0) (hq : q.2 ≠ 0) :
    RatRel p q ↔ (p.1 : ℚ) / p.2 = (q.1 : ℚ) / q.2 := by
  simp only [RatRel]
  have h := div_eq_div_iff (a := (p.1 : ℚ)) (b := (p.2 : ℚ)) (c := (q.1 : ℚ)) (d := (q.2 : ℚ))
    (by exact_mod_cast hp) (by exact_mod_cast hq)
  rw [h]
  constructor
  · intro hh; exact_mod_cast hh
  · intro hh; exact_mod_cast hh

theorem rat_surj : ∀ r : ℚ, ∃ p : ℤ × ℤ, p.2 ≠ 0 ∧ (p.1 : ℚ) / p.2 = r := by
  intro r
  refine ⟨(r.num, (r.den : ℤ)), ?_, ?_⟩
  · have h : (r.den : ℤ) ≠ 0 := by
      have := Rat.den_nz r
      exact_mod_cast this
    simp
  · exact Rat.num_div_den r

theorem ratPairLt_iff {p q : ℤ × ℤ} (hp : 0 < p.2) (hq : 0 < q.2) :
    RatPairLt p q ↔ (p.1 : ℚ) / p.2 < (q.1 : ℚ) / q.2 := by
  have hpq : (0:ℚ) < (p.2 : ℚ) := by exact_mod_cast hp
  have hqq : (0:ℚ) < (q.2 : ℚ) := by exact_mod_cast hq
  rw [div_lt_div_iff₀ hpq hqq]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem ratOrder_compat {p p' q q' : ℤ × ℤ} (hp : 0 < p.2) (hp' : 0 < p'.2)
    (hq : 0 < q.2) (hq' : 0 < q'.2) (hpp' : RatRel p p') (hqq' : RatRel q q') :
    RatPairLt p q ↔ RatPairLt p' q' := by
  have h1 : (p.1 : ℚ) / p.2 = (p'.1 : ℚ) / p'.2 := (ratRel_iff_div (by omega) (by omega)).mp hpp'
  have h2 : (q.1 : ℚ) / q.2 = (q'.1 : ℚ) / q'.2 := (ratRel_iff_div (by omega) (by omega)).mp hqq'
  rw [ratPairLt_iff hp hq, ratPairLt_iff hp' hq', h1, h2]

theorem rat_mediant_between {p r q s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (h : (p : ℚ) / q < (r : ℚ) / s) :
    (p : ℚ) / q < ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) ∧
      ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) < (r : ℚ) / s := by
  have hq0 : (0:ℚ) < q := by exact_mod_cast hq
  have hs0 : (0:ℚ) < s := by exact_mod_cast hs
  have hqne : (q:ℚ) ≠ 0 := ne_of_gt hq0
  have hsne : (s:ℚ) ≠ 0 := ne_of_gt hs0
  have hden : (0:ℚ) < 2 * (q:ℚ) * s := by positivity
  have hps : (p : ℚ) * s < (r : ℚ) * q := by
    rw [div_lt_div_iff₀ hq0 hs0] at h
    exact h
  constructor
  · rw [div_lt_div_iff₀ hq0 hden]
    push_cast
    nlinarith [mul_pos hq0 hs0, hps]
  · rw [div_lt_div_iff₀ hden hs0]
    push_cast
    nlinarith [mul_pos hq0 hs0, hps]

/-! ## B.3 √2 and incompleteness of ℚ -/

theorem no_coprime_sq_two (p q : ℕ) (_hq : q ≠ 0) (hcop : Nat.Coprime p q) :
    p ^ 2 ≠ 2 * q ^ 2 := by
  intro h
  have h2p : 2 ∣ p ^ 2 := ⟨q ^ 2, by omega⟩
  have h2p' : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2p
  rcases h2p' with ⟨k, rfl⟩
  have hq2 : q ^ 2 = 2 * k ^ 2 := by
    have : (2 * k) ^ 2 = 2 * q ^ 2 := h
    nlinarith
  have h2q : 2 ∣ q ^ 2 := ⟨k ^ 2, by omega⟩
  have h2q' : 2 ∣ q := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2q
  have hg : 2 ∣ Nat.gcd (2 * k) q := Nat.dvd_gcd ⟨k, by ring⟩ h2q'
  rw [hcop.gcd_eq_one] at hg
  norm_num at hg

theorem sqrt2_not_rat : ¬ ∃ r : ℚ, (r : ℝ) ^ 2 = 2 := by
  rintro ⟨r, hr⟩
  have hsq : (r : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; exact hr
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact irrational_sqrt_two ⟨r, h⟩
  · exact irrational_sqrt_two ⟨-r, by rw [Rat.cast_neg, h]; simp⟩

theorem sqrt2_irrational : Irrational (Real.sqrt 2) := irrational_sqrt_two

theorem sqrt2_set_upper_bound : ∀ x : ℚ, x ^ 2 < 2 → x ≤ 2 := by
  intro x hx
  by_contra h
  push Not at h
  have hx0 : (0 : ℚ) < x := by linarith
  nlinarith

theorem sqrt2_set_no_lub : ¬ ∃ M : ℚ, IsLUB {x : ℚ | x ^ 2 < 2} M := by
  rintro ⟨M, hM⟩
  obtain ⟨hMub, hMleast⟩ := hM
  set S : Set ℚ := {x : ℚ | x ^ 2 < 2}
  have h0S : (0:ℚ) ∈ S := by simp [S]
  have hM0 : (0:ℚ) ≤ M := hMub h0S
  -- (1) for x ≥ 0: x^2 < 2 ↔ (x:ℝ) < √2
  have hlt : ∀ x : ℚ, 0 ≤ x → (x^2 < 2 ↔ (x:ℝ) < Real.sqrt 2) := by
    intro x hx0
    have hxr : (0:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx0
    constructor
    · intro h
      by_contra hge
      push Not at hge
      have h2 : (Real.sqrt 2)^2 ≤ (x:ℝ)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hge 2
      rw [Real.sq_sqrt (by norm_num)] at h2
      have h3 : (2:ℝ) ≤ (x:ℝ)^2 := by linarith
      have hq : (2:ℚ) ≤ x^2 := by exact_mod_cast h3
      linarith
    · intro hx
      have h2 : (x:ℝ)^2 < (Real.sqrt 2)^2 := by
        have hsq : (Real.sqrt 2)^2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
        have : (0:ℝ) < Real.sqrt 2 := by
          rcases lt_trichotomy (Real.sqrt 2) 0 with hc | hc | hc
          · nlinarith [Real.sqrt_nonneg 2]
          · nlinarith [Real.sqrt_nonneg 2]
          · exact hc
        nlinarith
      rw [Real.sq_sqrt (by norm_num)] at h2
      exact_mod_cast h2
  -- (2) split on M^2 vs 2
  rcases lt_trichotomy (M^2) 2 with hcase | hcase | hcase
  · -- M^2 < 2: q ∈ (M, √2) contradicts M being an upper bound
    have hMlt : (M:ℝ) < Real.sqrt 2 := (hlt M hM0).mp hcase
    obtain ⟨q, hMq, hq⟩ := exists_rat_btwn hMlt
    have hq0 : (0:ℚ) ≤ q := by
      have : (0:ℝ) ≤ (q:ℝ) := le_trans (by exact_mod_cast hM0) (le_of_lt hMq)
      exact_mod_cast this
    have hqS : q ∈ S := (hlt q hq0).mpr hq
    have hMq' : (M:ℚ) < q := by exact_mod_cast hMq
    have := hMub hqS
    linarith
  · -- M^2 = 2: irrationality
    exact sqrt2_not_rat ⟨M, by exact_mod_cast hcase⟩
  · -- 2 < M^2: q ∈ (√2, M) is an upper bound, contradicting leastness
    have hMpos : (0:ℚ) < M := by
      rcases lt_trichotomy M 0 with h | h | h
      · have : (0:ℚ) ≤ M^2 := sq_nonneg M
        linarith
      · rw [h] at hcase; norm_num at hcase
      · exact h
    have hMposR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hMpos
    have hMlt : Real.sqrt 2 < (M:ℝ) := by
      by_contra hcon
      push Not at hcon
      have hMsq : (M:ℝ)^2 ≤ (Real.sqrt 2)^2 := pow_le_pow_left₀ hMposR.le hcon 2
      rw [Real.sq_sqrt (by norm_num)] at hMsq
      have hMq : M^2 ≤ 2 := by exact_mod_cast hMsq
      linarith
    obtain ⟨q, hq, hqM⟩ := exists_rat_btwn hMlt
    have hqposR : (0:ℝ) < (q:ℝ) := lt_trans (by
      by_contra hc; push Not at hc
      have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2]) hq
    have hqub : ∀ x ∈ S, x ≤ q := by
      intro x hx
      rcases lt_trichotomy x 0 with hxneg | hxzero | hxpos
      · have : (x:ℝ) < 0 := by exact_mod_cast hxneg
        have : (0:ℝ) < (q:ℝ) := hqposR
        have hle : (x:ℝ) ≤ (q:ℝ) := by linarith
        exact_mod_cast hle
      · rw [hxzero]
        have : (0:ℝ) ≤ (q:ℝ) := le_of_lt hqposR
        exact_mod_cast this
      · have hxlt : (x:ℝ) < Real.sqrt 2 := (hlt x (le_of_lt hxpos)).mp hx
        have h2 : (x:ℝ) < (q:ℝ) := lt_trans hxlt hq
        exact_mod_cast h2.le
    have hle : M ≤ q := (isLUB_iff_le_iff.mp ⟨hMub, hMleast⟩ q).mpr hqub
    have hqM' : (q:ℚ) < M := by exact_mod_cast hqM
    linarith

theorem rat_not_complete : ¬ Complete ℚ := by
  intro hc
  have hne : ({x : ℚ | x ^ 2 < 2}).Nonempty := ⟨0, by simp⟩
  have hb : BddAbove {x : ℚ | x ^ 2 < 2} := by
    refine ⟨2, ?_⟩
    intro x hx
    exact sqrt2_set_upper_bound x hx
  obtain ⟨M, hM⟩ := hc _ hne hb
  exact sqrt2_set_no_lub ⟨M, hM⟩

/-! ## B.4 Dedekind cuts -/

theorem rational_cut_exists (r : ℚ) : ∃ c : DedekindCut, c.A = {x : ℚ | x < r} := by
  refine ⟨⟨{x : ℚ | x < r}, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact ⟨r - 1, by simp⟩
  · intro h
    have : r ∈ ({x : ℚ | x < r} : Set ℚ) := by
      rw [h]; trivial
    exact lt_irrefl r this
  · intro a ha b hb
    simp only [Set.mem_setOf_eq] at ha hb
    push Not at hb
    exact lt_of_lt_of_le ha hb
  · intro a ha
    simp only [Set.mem_setOf_eq] at ha
    refine ⟨(a + r) / 2, ?_, ?_⟩
    · simp only [Set.mem_setOf_eq]; linarith
    · linarith

theorem dedekind_cut_complete (s : Set DedekindCut) (hne : s.Nonempty)
    (hbdd : ∃ u : DedekindCut, ∀ c ∈ s, CutLe c u) :
    ∃ l : DedekindCut, l.A = cutUnion s ∧ (∀ c ∈ s, CutLe c l) ∧
      ∀ u : DedekindCut, (∀ c ∈ s, CutLe c u) → CutLe l u := by
  obtain ⟨u, hu⟩ := hbdd
  have hne' : (cutUnion s).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨q, hq⟩ := c.nonempty
    exact ⟨q, c, hc, hq⟩
  have hnotuniv : cutUnion s ≠ Set.univ := by
    intro h
    have : ∀ c ∈ s, c.A ≠ Set.univ := by
      intro c hc heq
      -- c.A ⊆ u.A, so if c.A = univ then u.A = univ
      have : u.A = Set.univ := by
        apply Set.eq_univ_of_univ_subset
        rw [← heq]
        intro x hx
        by_contra hx'
        -- impossible: need a term of univ
        exact hx' (hu c hc hx)
      exact u.not_univ this
    -- pick a cut c ∈ s and a point q ∉ u.A; q ∉ cutUnion s but q ∈ univ
    obtain ⟨c, hc⟩ := hne
    have hne_u : u.A ≠ Set.univ := u.not_univ
    obtain ⟨q, hq⟩ : ∃ q, q ∉ u.A := by
      by_contra hcon; push Not at hcon
      exact u.not_univ (Set.eq_univ_of_forall hcon)
    have hq' : q ∈ cutUnion s := by rw [h]; trivial
    obtain ⟨c', hc', hqc'⟩ := hq'
    exact hq (hu c' hc' hqc')
  have hlt : ∀ a ∈ cutUnion s, ∀ b, b ∉ cutUnion s → a < b := by
    intro a ha b hb
    obtain ⟨c, hc, hac⟩ := ha
    by_contra hge
    push Not at hge
    have hbc : b ∈ c.A := by
      by_cases h : b ∈ c.A
      · exact h
      · exact absurd (c.lt_of_mem a hac b h) (by linarith)
    exact hb ⟨c, hc, hbc⟩
  have hnomax : ∀ a ∈ cutUnion s, ∃ a' ∈ cutUnion s, a < a' := by
    intro a ha
    obtain ⟨c, hc, hac⟩ := ha
    obtain ⟨a', ha'c, hlt'⟩ := c.no_max a hac
    exact ⟨a', ⟨c, hc, ha'c⟩, hlt'⟩
  refine ⟨⟨cutUnion s, hne', hnotuniv, hlt, hnomax⟩, rfl, ?_, ?_⟩
  · intro c hc x hx
    exact ⟨c, hc, hx⟩
  · intro u' hu' x hx
    obtain ⟨c, hc, hxc⟩ := hx
    exact hu' c hc hxc

/-! ## B.5 The complex field is not ordered -/

/-- No linear order on `ℂ` makes it a strictly ordered ring (with the standard
field operations). -/
theorem complex_not_ordered_field :
    ¬ ∃ L : LinearOrder ℂ, @IsStrictOrderedRing ℂ _ L.toPartialOrder := by
  rintro ⟨L, hS⟩
  -- Work inside the order L.
  let _ := L
  have _ := hS
  have hsq_pos : ∀ a : ℂ, a ≠ 0 → 0 < a ^ 2 := fun a ha => sq_pos_of_ne_zero ha
  have hIpos : 0 < (Complex.I) ^ 2 := hsq_pos Complex.I Complex.I_ne_zero
  have hneg : 0 < (-1 : ℂ) := by rw [← Complex.I_sq]; exact hIpos
  have h1pos : 0 < (1 : ℂ) := by
    have h := hsq_pos (1 : ℂ) one_ne_zero
    simp
  have hsum : (0 : ℂ) < 0 := by
    have hadd : 0 < (-1 : ℂ) + 1 := add_pos hneg h1pos
    simp at hadd
  exact lt_irrefl (0 : ℂ) hsum

/-! ### Bundled statements (matching `Challenge.lean`) -/

/-- A.9 proposition 7(i) bundled: the extension order is reflexive and transitive. -/
theorem extends_order {Name : Type} [DecidableEq Name] :
    (∀ N : Net Name, Extends N N) ∧
    (∀ M N K : Net Name, Extends M N → Extends N K → Extends M K) :=
  ⟨extends_refl, fun _ _ _ h1 h2 => extends_trans h1 h2⟩

/-- A.9 proposition 8(i) bundled: facts true in `M` persist in every extension
`N` — link edges with their endpoints, internal entries, and difference edges
with their endpoints. -/
theorem extends_persist {Name : Type} [DecidableEq Name] {M N : Net Name}
    (hWF : WF M) (h : Extends M N) :
    (∀ e ∈ M.EL, e ∈ N.EL) ∧ (∀ x, M.iota x ⊆ N.iota x) ∧ (∀ e ∈ M.ED, e ∈ N.ED) ∧
      (∀ e ∈ M.EL, M.endL e = N.endL e) ∧ (∀ e ∈ M.ED, M.endD e = N.endD e) :=
  ⟨fun _ he => extends_EL_subset h he, fun x => extends_iota_subset hWF h x,
    fun _ he => extends_ED_subset h he,
    fun _ he => (extends_endL_same hWF h he).symm, fun _ he => (extends_endD_same hWF h he).symm⟩

/-- B.1 bundled: `ℕ` has order type ω. -/
theorem nat_order_type : Discrete ℕ ∧ (∃ m : ℕ, ∀ n : ℕ, m ≤ n) ∧
    (∀ M : ℕ, ∃ n : ℕ, M < n) :=
  ⟨nat_discrete, nat_omega⟩

/-- B.1 bundled: `ℤ` is discrete and has no endpoints. -/
theorem int_order_type : Discrete ℤ ∧ (∀ a : ℤ, ∃ b : ℤ, b < a) ∧
    (∀ a : ℤ, ∃ b : ℤ, a < b) :=
  ⟨int_discrete, int_no_endpoints⟩

/-- B.1 bundled: `ℚ` is dense and has no endpoints. -/
theorem rat_order_type : DenselyOrdered ℚ ∧ (∀ a : ℚ, ∃ b : ℚ, b < a) ∧
    (∀ a : ℚ, ∃ b : ℚ, a < b) :=
  rat_dense_order

/-- B.1 bundled: `ℝ` is complete, dense, and has no endpoints. -/
theorem real_order_type : Complete ℝ ∧ DenselyOrdered ℝ ∧
    (∀ a : ℝ, ∃ b : ℝ, b < a) ∧ (∀ a : ℝ, ∃ b : ℝ, a < b) :=
  real_complete_order

/-- B.2 bundled: the integer-pair relation is an equivalence and its classes
are the integers. -/
theorem int_pair_equiv : Equivalence IntRel :=
  intRel_equivalence

/-- B.2 bundled: integer pair classes. -/
theorem int_pair_class : (∀ k : ℤ, ∃ p : ℕ × ℕ, (p.1 : ℤ) - p.2 = k) ∧
    (∀ p q : ℕ × ℕ, IntRel p q ↔ (p.1 : ℤ) - p.2 = (q.1 : ℤ) - q.2) ∧
    (∀ p : ℕ × ℕ, ∀ a : ℕ, IntRel p (a, a) ↔ p.1 = p.2) :=
  ⟨intRel_surj, intRel_iff_sub, intRel_zero_class⟩

/-- B.2 bundled: rational pairs. -/
theorem rat_pair_equiv :
    (∀ p : ℤ × ℤ, p.2 ≠ 0 → RatRel p p) ∧
    (∀ p q : ℤ × ℤ, RatRel p q → RatRel q p) ∧
    (∀ p q r : ℤ × ℤ, p.2 ≠ 0 → q.2 ≠ 0 → r.2 ≠ 0 →
      RatRel p q → RatRel q r → RatRel p r) ∧
    (∀ p q : ℤ × ℤ, p.2 ≠ 0 → q.2 ≠ 0 → (RatRel p q ↔ (p.1 : ℚ) / p.2 = (q.1 : ℚ) / q.2)) ∧
    (∀ r : ℚ, ∃ p : ℤ × ℤ, p.2 ≠ 0 ∧ (p.1 : ℚ) / p.2 = r) := by
  obtain ⟨h1, h2, h3⟩ := ratRel_equiv
  refine ⟨h1, h2, h3, ?_, rat_surj⟩
  intro p q hp hq
  exact ratRel_iff_div hp hq

/-- B.2 bundled: rational-pair order and density. -/
theorem rat_pair_order :
    (∀ p p' q q' : ℤ × ℤ, 0 < p.2 → 0 < p'.2 → 0 < q.2 → 0 < q'.2 →
      RatRel p p' → RatRel q q' → (RatPairLt p q ↔ RatPairLt p' q')) ∧
    (∀ p r q s : ℤ, 0 < q → 0 < s → (p : ℚ) / q < (r : ℚ) / s →
      (p : ℚ) / q < ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) ∧
        ((p * s + r * q : ℤ) : ℚ) / (2 * q * s) < (r : ℚ) / s) :=
  ⟨fun _ _ _ _ hp hp' hq hq' h1 h2 => ratOrder_compat hp hp' hq hq' h1 h2,
   fun _ _ _ _ hq hs h => rat_mediant_between hq hs h⟩

/-- B.3 bundled: no coprime pair with nonzero denominator satisfies `p² = 2q²`. -/
theorem sqrt2_no_coprime_pair : ∀ p q : ℕ, q ≠ 0 → Nat.Coprime p q → p ^ 2 ≠ 2 * q ^ 2 :=
  no_coprime_sq_two

/-- B.3 bundled: `√2` is irrational, `{x : ℚ | x² < 2}` is bounded above by 2
with no least upper bound, so `ℚ` is not complete. -/
theorem sqrt2_irrational_and_rat_not_complete :
    Irrational (Real.sqrt 2) ∧
    (∀ x : ℚ, x ^ 2 < 2 → x ≤ 2) ∧
    (¬ ∃ M : ℚ, IsLUB {x : ℚ | x ^ 2 < 2} M) ∧
    ¬ Complete ℚ :=
  ⟨sqrt2_irrational, sqrt2_set_upper_bound, sqrt2_set_no_lub, rat_not_complete⟩

/-- B.4 bundled: rational cuts. -/
theorem dedekind_rational_cut (r : ℚ) :
    ∃ c : DedekindCut, c.A = {x : ℚ | x < r} :=
  rational_cut_exists r

/-- B.4 bundled: completeness of the cut order. -/
theorem dedekind_complete (s : Set DedekindCut) (hne : s.Nonempty)
    (hbdd : ∃ u : DedekindCut, ∀ c ∈ s, CutLe c u) :
    ∃ l : DedekindCut, l.A = cutUnion s ∧ (∀ c ∈ s, CutLe c l) ∧
      (∀ u : DedekindCut, (∀ c ∈ s, CutLe c u) → CutLe l u) :=
  dedekind_cut_complete s hne hbdd

end DLR
