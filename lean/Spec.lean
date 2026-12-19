import Mathlib

/-!
# DLR — trusted statement layer (definitions only)

This file contains **definitions only**: no theorem, no lemma, no proof, no
placeholder.  It imports Mathlib and nothing else, so it can be read and compiled
on its own.

It is the single trusted file for the statements in `Challenge.lean`:
whoever reads this file knows exactly what every theorem in `Challenge.lean`
means.  The proof development (`DLR/`) is untrusted input that is checked
against those statements by Lean's kernel (and by `lake comparator`).

References are to *Constructibility and minimum derivation length in DLR
networks* (v0.5.0, DOI 10.5281/zenodo.24964382).
-/

namespace DLR

open Finset

variable {Name : Type} [DecidableEq Name]

/-! ## Networks and subnetworks -/

/-- A subnetwork: a set of terms together with a set of edges. -/
structure Sub (Name : Type) where
  terms : Finset Name
  edges : Finset Name
  deriving DecidableEq

/-- A network.  `endD e` is the two-element endpoint set of a difference edge;
`endL e` is the two-element endpoint multiset of a link edge (a self-loop is
`{a, a}`). -/
structure Net (Name : Type) [DecidableEq Name] where
  V : Finset Name
  ED : Finset Name
  EL : Finset Name
  endD : Name → Finset Name
  endL : Name → Multiset Name
  iota : Name → Finset (Sub Name)

/-- `S` is a subnetwork of `N`: its terms lie in `V`, its edges in `ED ∪ EL`,
and every selected edge has both endpoints in `S.terms`. -/
def IsSub (N : Net Name) (S : Sub Name) : Prop :=
  S.terms ⊆ N.V ∧ S.edges ⊆ N.ED ∪ N.EL ∧
    (∀ e ∈ S.edges, e ∈ N.ED → N.endD e ⊆ S.terms) ∧
    (∀ e ∈ S.edges, e ∈ N.EL → ∀ x ∈ N.endL e, x ∈ S.terms)

/-- Well-formedness of a finite network: the three kinds of names are
disjoint, every edge has two endpoints (two distinct ones for a difference
edge, possibly equal for a link edge), endpoints live in `V`, every internal
entry is a subnetwork, and `iota` is empty outside `V` and for absent edges. -/
structure WF (N : Net Name) : Prop where
  disj_V_ED : Disjoint N.V N.ED
  disj_V_EL : Disjoint N.V N.EL
  disj_ED_EL : Disjoint N.ED N.EL
  endD_card : ∀ e ∈ N.ED, (N.endD e).card = 2
  endD_sub : ∀ e ∈ N.ED, N.endD e ⊆ N.V
  endL_card : ∀ e ∈ N.EL, (N.endL e).card = 2
  endL_sub : ∀ e ∈ N.EL, ∀ x ∈ N.endL e, x ∈ N.V
  isSub : ∀ x ∈ N.V, ∀ S ∈ N.iota x, IsSub N S
  iota_empty : ∀ x, x ∉ N.V → N.iota x = ∅
  endD_empty : ∀ e, e ∉ N.ED → N.endD e = ∅
  endL_zero : ∀ e, e ∉ N.EL → N.endL e = 0

/-- `y` is a member of `x`: `y` lies in some internal subnetwork of `x`. -/
def mem (N : Net Name) (y x : Name) : Prop :=
  ∃ S ∈ N.iota x, y ∈ S.terms

/-- `y ◁* x`: `y` is reachable from `x` by repeatedly taking members. -/
def Reach (N : Net Name) (y x : Name) : Prop :=
  Relation.ReflTransGen (fun a b => mem N a b) y x

/-- `y ◁⁺ x`: at least one step. -/
def Reach1 (N : Net Name) (y x : Name) : Prop :=
  Relation.TransGen (fun a b => mem N a b) y x

/-- Membership closure of the terms of `S`, computed in `N`. -/
def cl (N : Net Name) (S : Sub Name) (t : Name) : Prop :=
  ∃ x ∈ S.terms, Reach N t x

/-- The empty network. -/
def emptyNet (Name : Type) [DecidableEq Name] : Net Name :=
  { V := ∅, ED := ∅, EL := ∅, endD := fun _ => ∅, endL := fun _ => 0,
    iota := fun _ => ∅ }

/-- Number of difference edges incident with `x`. -/
def diffDegree (N : Net Name) (x : Name) : Nat :=
  (N.ED.filter (fun e => decide (x ∈ N.endD e))).card

/-- **(a)** Difference edges match exactly the terms without internals:
a term with empty `iota` is an endpoint of exactly one difference edge, and a
term with nonempty `iota` is an endpoint of none. -/
def Matching (N : Net Name) : Prop :=
  ∀ x ∈ N.V,
    ((N.iota x = ∅ ∧ diffDegree N x = 1) ∨
     (N.iota x ≠ ∅ ∧ diffDegree N x = 0))

/-- **(b)** Every internal subnetwork contains an edge. -/
def InternalsHaveEdges (N : Net Name) : Prop :=
  ∀ x, ∀ S ∈ N.iota x, S.edges.Nonempty

/-- **(c)** Membership is acyclic. -/
def Acyclic (N : Net Name) : Prop :=
  ∀ x, ¬ Reach1 N x x

/-- The two-term network produced by `D₁`: terms `0, 1`, one difference edge `2`. -/
def d1Net : Net Nat :=
  { V := {0, 1}, ED := {2}, EL := ∅,
    endD := fun e => if e = 2 then {0, 1} else ∅,
    endL := fun _ => 0,
    iota := fun _ => ∅ }

/-! ## One-step operations -/

/-- Add a fresh pair of terms `a, b` (no internals) and a fresh difference
edge `d` with endpoints `{a, b}`. -/
def addD (N : Net Name) (a b d : Name) : Net Name :=
  { V := insert a (insert b N.V)
    ED := insert d N.ED
    EL := N.EL
    endD := Function.update N.endD d {a, b}
    endL := N.endL
    iota := Function.update (Function.update N.iota a ∅) b ∅ }

/-- Add a fresh link edge `l` with endpoints the multiset `{a, b}`. -/
def addL (N : Net Name) (a b l : Name) : Net Name :=
  { N with EL := insert l N.EL, endL := Function.update N.endL l ({a, b} : Multiset Name) }

/-- Create a fresh term `t` whose only internal is `S`. -/
def addRnew (N : Net Name) (S : Sub Name) (t : Name) : Net Name :=
  { N with V := insert t N.V, iota := Function.update N.iota t {S} }

/-- Add `S` to the internals of an existing term `t`. -/
def addRreuse (N : Net Name) (S : Sub Name) (t : Name) : Net Name :=
  { N with iota := Function.update N.iota t (insert S (N.iota t)) }

/-- `a` is a fresh name for `N`: absent from terms and both edge sets. -/
def Fresh (N : Net Name) (a : Name) : Prop :=
  a ∉ N.V ∧ a ∉ N.ED ∧ a ∉ N.EL

/-- One legal operation instance from `N` to `N'` (the five DLR rules
`D₁`, `D(x)`, `L(a,b)`, `R⁺(S)`, `R⁰(S,t)`). -/
inductive Step : Net Name → Net Name → Prop where
  | d1 (N : Net Name) (hV : N.V = ∅) (a b d : Name)
      (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
      (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
      Step N (addD N a b d)
  | d (N : Net Name) (x : Name) (hx : x ∈ N.V) (a b d : Name)
      (ha : Fresh N a) (hb : Fresh N b) (hd : Fresh N d)
      (hab : a ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
      Step N (addD N a b d)
  | link (N : Net Name) (a b : Name) (ha : a ∈ N.V) (hb : b ∈ N.V) (l : Name)
      (hl : Fresh N l) :
      Step N (addL N a b l)
  | rNew (N : Net Name) (S : Sub Name) (t : Name)
      (hS : IsSub N S) (hne : S.edges.Nonempty) (ht : Fresh N t) :
      Step N (addRnew N S t)
  | rReuse (N : Net Name) (S : Sub Name) (t : Name)
      (hS : IsSub N S) (hne : S.edges.Nonempty) (tV : t ∈ N.V)
      (tne : N.iota t ≠ ∅) (hnotin : S ∉ N.iota t) (hcl : ¬ cl N S t) :
      Step N (addRreuse N S t)

/-- A network is reachable if a finite sequence of legal steps leads to it
from the empty network. -/
def Reachable (N : Net Name) : Prop := Relation.ReflTransGen Step (emptyNet Name) N

/-! ## Size, derivations, embeddings -/

/-- Energy: number of edges plus number of internal entries. -/
def energy (N : Net Name) : Nat :=
  N.ED.card + N.EL.card + ∑ x ∈ N.V, (N.iota x).card

/-- A derivation of exactly `k` steps from `M` to `N`. -/
inductive Deriv (Name : Type) [DecidableEq Name] : Net Name → Net Name → Nat → Prop where
  | refl (N : Net Name) : Deriv Name N N 0
  | step {M M' N : Net Name} {k : Nat} : Step M M' → Deriv Name M' N k → Deriv Name M N (k + 1)

/-- Rename a subnetwork along `f`. -/
def mapSub (f : Name → Name) (S : Sub Name) : Sub Name :=
  ⟨S.terms.image f, S.edges.image f⟩

/-- An embedding of networks: injective on terms and on edges, preserves edge
kinds and endpoints, and sends each internal subnetwork of `X` to an internal
subnetwork of the image term in `N`. -/
structure Emb (f : Name → Name) (X N : Net Name) : Prop where
  inj : Function.Injective f
  V_mem : ∀ x ∈ X.V, f x ∈ N.V
  ED_mem : ∀ e ∈ X.ED, f e ∈ N.ED
  EL_mem : ∀ e ∈ X.EL, f e ∈ N.EL
  endD_img : ∀ e ∈ X.ED, (X.endD e).image f = N.endD (f e)
  endL_img : ∀ e ∈ X.EL, (X.endL e).map f = N.endL (f e)
  iota_img : ∀ x ∈ X.V, ∀ S ∈ X.iota x, mapSub f S ∈ N.iota (f x)

/-- `X` embeds into `N`. -/
def Embeds (X N : Net Name) : Prop := ∃ f, Emb f X N

/-- `X` is embeddable if it embeds into some constructible (reachable) network. -/
def Embeddable (X : Net Name) : Prop :=
  ∃ N, Reachable N ∧ Embeds X N

/-! ## Terms without internals and difference-edge matching -/

/-- Terms with empty internal sets. -/
def zeroIota (X : Net Name) : Finset Name :=
  X.V.filter (fun x => decide (X.iota x = ∅))

/-- All terms that are endpoints of some difference edge of `X`. -/
def ends (X : Net Name) : Finset Name :=
  X.ED.biUnion (fun d => X.endD d)

/-- Terms with empty internals that are not endpoints of a difference edge. -/
def unmatched (X : Net Name) : Finset Name :=
  zeroIota X \ ends X

/-- The conditions inherited by a network embedded into a constructible host:
difference edges form a matching on terms with empty internals, internals
contain edges, and membership is acyclic.  Terms with empty internals need not
be matched yet. -/
structure Stage (X : Net Name) : Prop where
  wf : WF X
  endpoints_zero : ∀ d ∈ X.ED, ∀ x ∈ X.endD d, X.iota x = ∅
  match_disj : ∀ d ∈ X.ED, ∀ d' ∈ X.ED, d ≠ d' → ∀ x, x ∈ X.endD d → x ∈ X.endD d' → False
  ihe : InternalsHaveEdges X
  acyclic : Acyclic X

/-- `⌈n/2⌉` in natural-number arithmetic. -/
def ceilHalf (n : Nat) : Nat := n / 2 + n % 2

/-- Number of difference edges to add in order to match up all unmatched terms. -/
def extraEdges (X : Net Name) : Nat := ceilHalf (unmatched X).card

/-- Minimum raw length of an embeddable network, as the least energy of a
reachable host containing a copy of it. -/
noncomputable def rawLen (X : Net Name) : Nat :=
  sInf { n : Nat | ∃ N, Reachable N ∧ Embeds X N ∧ energy N = n }

/-! ## Rule instances, blocking, relabeling, extension -/

/-- A rule instance with its data (fresh names included). -/
inductive Op (Name : Type) where
  | d1 (a b d : Name) : Op Name
  | dx (x a b d : Name) : Op Name
  | lnk (a b l : Name) : Op Name
  | rnew (S : Sub Name) (t : Name) : Op Name
  | reuse (S : Sub Name) (t : Name) : Op Name

/-- Result of applying an instance to a network. -/
noncomputable def Op.net (N : Net Name) : Op Name → Net Name
  | d1 a b d => addD N a b d
  | dx _ a b d => addD N a b d
  | lnk a b l => addL N a b l
  | rnew S t => addRnew N S t
  | reuse S t => addRreuse N S t

/-- `op` is a legal instance at `N`. -/
noncomputable def Op.Valid (N : Net Name) : Op Name → Prop
  | d1 a b d => N.V = ∅ ∧ Fresh N a ∧ Fresh N b ∧ Fresh N d ∧
      a ≠ b ∧ d ≠ a ∧ d ≠ b
  | dx x a b d => x ∈ N.V ∧ Fresh N a ∧ Fresh N b ∧ Fresh N d ∧
      a ≠ b ∧ d ≠ a ∧ d ≠ b
  | lnk a b l => a ∈ N.V ∧ b ∈ N.V ∧ Fresh N l
  | rnew S t => IsSub N S ∧ S.edges.Nonempty ∧ Fresh N t
  | reuse S t => IsSub N S ∧ S.edges.Nonempty ∧ t ∈ N.V ∧ N.iota t ≠ ∅ ∧
      S ∉ N.iota t ∧ ¬ cl N S t

/-- Fresh names introduced by an instance. -/
def Op.outputs : Op Name → Finset Name
  | d1 a b d => {a, b, d}
  | dx _ a b d => {a, b, d}
  | lnk _ _ l => {l}
  | rnew _ t => {t}
  | reuse _ _ => ∅

/-- Two recursions are blocked when they are attachments `(S,t)` and `(S',t')`
with `t ∈ cl(S')` and `t' ∈ cl(S)`. -/
def Blocked (N : Net Name) (op1 op2 : Op Name) : Prop :=
  ∃ S S' : Sub Name, ∃ t t' : Name,
    op1 = Op.reuse S t ∧ op2 = Op.reuse S' t' ∧ cl N S' t ∧ cl N S t'

/-- `D₁` is excluded from the commutation statement. -/
def notD1 (op : Op Name) : Prop := ∀ a b d, op ≠ Op.d1 a b d

/-- Rename a network along a bijection `e` on names. -/
def relabel (e : Name ≃ Name) (N : Net Name) : Net Name where
  V := N.V.image e
  ED := N.ED.image e
  EL := N.EL.image e
  endD d := (N.endD (e.symm d)).image e
  endL d := (N.endL (e.symm d)).map e
  iota d := (N.iota (e.symm d)).image (mapSub e)

/-- Extension: `N'` is obtained from `N` by finitely many operations. -/
def Extends (N N' : Net Name) : Prop := Relation.ReflTransGen Step N N'


/-! ## Appendix B: order types, integer/rational constructions, Dedekind cuts -/

/-- A linear order is discrete if every element that has a successor has an
immediate successor. -/
def Discrete (α : Type*) [LinearOrder α] : Prop :=
  ∀ a : α, (∃ b, a < b) → ∃ b, a < b ∧ ∀ c, a < c → b ≤ c

/-- A linear order is complete if every nonempty bounded-above subset has a
least upper bound. -/
def Complete (α : Type*) [LinearOrder α] : Prop :=
  ∀ s : Set α, s.Nonempty → BddAbove s → ∃ a : α, IsLUB s a

/-- The integer-pair relation: `(a, b) ~ (c, d)` iff `a + d = b + c`. -/
def IntRel (p q : ℕ × ℕ) : Prop := p.1 + q.2 = q.1 + p.2

/-- The rational-pair relation: `(p, q) ~ (r, s)` iff `p s = r q`. -/
def RatRel (p q : ℤ × ℤ) : Prop := p.1 * q.2 = q.1 * p.2

/-- The order on positive-denominator rational pairs: `p/q < r/s` iff `p s < r q`. -/
def RatPairLt (p q : ℤ × ℤ) : Prop := p.1 * q.2 < q.1 * p.2


/-- A Dedekind cut of `ℚ`: a nonempty proper lower set with no greatest
element. -/
structure DedekindCut where
  A : Set ℚ
  nonempty : A.Nonempty
  not_univ : A ≠ Set.univ
  lt_of_mem : ∀ a ∈ A, ∀ b, b ∉ A → a < b
  no_max : ∀ a ∈ A, ∃ a' ∈ A, a < a'

/-- The order on cuts is inclusion of their lower parts. -/
def CutLe (x y : DedekindCut) : Prop := x.A ⊆ y.A

/-- The union of the lower parts of a family of cuts. -/
def cutUnion (s : Set DedekindCut) : Set ℚ := {q | ∃ c ∈ s, q ∈ c.A}

end DLR
