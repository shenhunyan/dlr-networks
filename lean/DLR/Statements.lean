/-
  DLR — a dependency-free Lean 4 skeleton.

  STATUS: the definitions and theorem statements below are COMPLETE and COMPILE
  (`lake build`).  The proofs of the four main theorems are still `sorry`; this
  file is therefore a *statement-level* target, not a machine-checked proof.
  Do not cite the Lean layer as verified until all `sorry`s are replaced.

  The finite sets of the paper are represented here as `List`, so this file
  needs no Mathlib and builds with the core Lean toolchain alone.  The executable
  reference implementation in `check/` uses true finite sets.
-/
import Init

namespace DLR

universe u

variable {Name : Type}
variable [DecidableEq Name]

/-- A subnetwork: a set (list) of terms together with a set (list) of edges. -/
structure Sub (Name : Type) where
  terms : List Name
  edges : List Name
  deriving DecidableEq

/-- A network.  `endD e` is the endpoint list of a difference edge (two
distinct terms); `endL e` is the endpoint multiset of a link edge (two terms,
possibly equal). -/
structure Net (Name : Type) [DecidableEq Name] where
  V : List Name
  ED : List Name
  EL : List Name
  endD : Name → List Name
  endL : Name → List Name
  iota : Name → List (Sub Name)

/-- A uniform point update for functions. -/
def upd {β : Type} [DecidableEq Name] (f : Name → β) (a : Name) (b : β) : Name → β :=
  fun x => if x = a then b else f x

/-- Well-formedness: finitely many, pairwise disjoint names; endpoints live in
`V`; each difference edge has two entries, each link edge two entries; every
internal is a subnetwork of the current network. -/
def IsSub (N : Net Name) (S : Sub Name) : Prop :=
  (∀ y, y ∈ S.terms → y ∈ N.V) ∧ (∀ e, e ∈ S.edges → e ∈ N.ED ∨ e ∈ N.EL)

def disjoint (l₁ l₂ : List Name) : Prop := ∀ x, x ∈ l₁ → x ∉ l₂

def WF (N : Net Name) : Prop :=
  N.V.Nodup ∧ N.ED.Nodup ∧ N.EL.Nodup ∧
  disjoint N.V N.ED ∧ disjoint N.V N.EL ∧ disjoint N.ED N.EL ∧
  (∀ e, e ∈ N.ED → (N.endD e).length = 2 ∧ ∀ x, x ∈ N.endD e → x ∈ N.V) ∧
  (∀ e, e ∈ N.EL → (N.endL e).length = 2 ∧ ∀ x, x ∈ N.endL e → x ∈ N.V) ∧
  (∀ x S, S ∈ N.iota x → IsSub N S)

/-- `y` is a member of `x`: `y` lies in some internal subnetwork of `x`. -/
def mem (N : Net Name) (y x : Name) : Prop :=
  ∃ S, S ∈ N.iota x ∧ y ∈ S.terms

/-- Reflexive-transitive reachability downward along `mem`. -/
inductive Reach (N : Net Name) : Name → Name → Prop where
  | refl (x : Name) : Reach N x x
  | tail {x y z : Name} : Reach N x y → mem N z y → Reach N x z

/-- At-least-one-step reachability. -/
inductive Reach1 (N : Net Name) : Name → Name → Prop where
  | one {y x : Name} : mem N y x → Reach1 N y x
  | tail {y x z : Name} : Reach1 N y x → mem N z x → Reach1 N y z

/-- Membership in the closure of the terms of `S`, computed in `N`. -/
def cl (N : Net Name) (S : Sub Name) (t : Name) : Prop :=
  ∃ x, x ∈ S.terms ∧ Reach N t x

/-- The empty network. -/
def emptyNet (Name : Type) [DecidableEq Name] : Net Name :=
  { V := [], ED := [], EL := [], endD := fun _ => [], endL := fun _ => [], iota := fun _ => [] }

/-- Difference-edge degree of a term. -/
def diffDegree (N : Net Name) (x : Name) : Nat :=
  (N.ED.filter (fun e => decide (x ∈ N.endD e))).length

/-- (a) Difference edges form a perfect matching on terms without internals and
no term with internals is an endpoint. -/
def Matching (N : Net Name) : Prop :=
  ∀ x, x ∈ N.V →
    ((N.iota x = [] ∧ diffDegree N x = 1) ∨ (N.iota x ≠ [] ∧ diffDegree N x = 0))

/-- (b) Every internal subnetwork contains an edge. -/
def InternalsHaveEdges (N : Net Name) : Prop :=
  ∀ x S, S ∈ N.iota x → S.edges ≠ []

/-- (c) The membership relation is acyclic. -/
def Acyclic (N : Net Name) : Prop := ∀ x, ¬ Reach1 N x x

/-! ### Operations and one-step validity -/

inductive Op (Name : Type) : Type where
  | d1
  | d (x : Name)
  | l (a b : Name)
  | rNew (S : Sub Name)
  | rReuse (S : Sub Name) (t : Name)

def addDistinction (N : Net Name) (a b d : Name) : Net Name :=
  { V := a :: b :: N.V
    ED := d :: N.ED
    EL := N.EL
    endD := upd N.endD d [a, b]
    endL := N.endL
    iota := upd (upd N.iota a []) b [] }

def addLink (N : Net Name) (a b l : Name) : Net Name :=
  { N with EL := l :: N.EL, endL := upd N.endL l [a, b] }

def addRnew (N : Net Name) (S : Sub Name) (t : Name) : Net Name :=
  { N with V := t :: N.V, iota := upd N.iota t [S] }

def addRreuse (N : Net Name) (S : Sub Name) (t : Name) : Net Name :=
  { N with iota := upd N.iota t (S :: N.iota t) }

/-- One legal operation instance from `N` to `N'`. -/
def ValidStep (N : Net Name) : Op Name → Net Name → Prop
  | .d1, N' =>
      N.V = [] ∧
      ∃ a b d, a ∉ N.V ∧ b ∉ N.V ∧ a ≠ b ∧ d ∉ N.ED ∧ d ∉ N.EL ∧
        N' = addDistinction N a b d
  | .d x, N' =>
      x ∈ N.V ∧
      ∃ a b d, a ∉ N.V ∧ b ∉ N.V ∧ a ≠ b ∧ d ∉ N.ED ∧ d ∉ N.EL ∧
        N' = addDistinction N a b d
  | .l a b, N' =>
      a ∈ N.V ∧ b ∈ N.V ∧
      ∃ l, l ∉ N.EL ∧ N' = addLink N a b l
  | .rNew S, N' =>
      S.edges ≠ [] ∧ IsSub N S ∧
      ∃ t, t ∉ N.V ∧ N' = addRnew N S t
  | .rReuse S t, N' =>
      t ∈ N.V ∧ N.iota t ≠ [] ∧ S.edges ≠ [] ∧ IsSub N S ∧
      S ∉ N.iota t ∧ ¬ cl N S t ∧
      N' = addRreuse N S t

/-- A derivation is a legal sequence of operation instances starting at `N`. -/
def DerivationFrom (N : Net Name) : List (Op Name) → Net Name → Prop
  | [], N' => N' = N
  | op :: rest, N' => ∃ N₁, ValidStep N op N₁ ∧ DerivationFrom N₁ rest N'

def HasDerivation (π : List (Op Name)) (N : Net Name) : Prop :=
  DerivationFrom (emptyNet Name) π N

/-! ### Isomorphism and embedding -/

/-- Image of an edge under a pair of edge maps, respecting edge kind in the
source network. -/
def mapEdge (N : Net Name) (fD fL : Name → Name) (e : Name) : Name :=
  if e ∈ N.ED then fD e else fL e

def mapSub (N : Net Name) (fV fD fL : Name → Name) (S : Sub Name) : Sub Name :=
  { terms := S.terms.map fV, edges := S.edges.map (mapEdge N fD fL) }

/-- Isomorphism of finite networks: bijections on terms and on each edge kind
preserving endpoints and internals. -/
structure Iso (N M : Net Name) : Type where
  fV : Name → Name
  fD : Name → Name
  fL : Name → Name
  mapsV : ∀ x, x ∈ N.V → fV x ∈ M.V
  injV : ∀ x y, x ∈ N.V → y ∈ N.V → fV x = fV y → x = y
  surjV : ∀ y, y ∈ M.V → ∃ x ∈ N.V, fV x = y
  mapsED : ∀ e, e ∈ N.ED → fD e ∈ M.ED
  injD : ∀ e e', e ∈ N.ED → e' ∈ N.ED → fD e = fD e' → e = e'
  surjED : ∀ e, e ∈ M.ED → ∃ e₀ ∈ N.ED, fD e₀ = e
  mapsEL : ∀ e, e ∈ N.EL → fL e ∈ M.EL
  injL : ∀ e e', e ∈ N.EL → e' ∈ N.EL → fL e = fL e' → e = e'
  surjEL : ∀ e, e ∈ M.EL → ∃ e₀ ∈ N.EL, fL e₀ = e
  endD_pres : ∀ e, e ∈ N.ED → M.endD (fD e) = (N.endD e).map fV
  endL_pres : ∀ e, e ∈ N.EL → M.endL (fL e) = (N.endL e).map fV
  iota_pres : ∀ x S, x ∈ N.V → S ∈ N.iota x → mapSub N fV fD fL S ∈ M.iota (fV x)
  iota_refl : ∀ x S', x ∈ N.V → S' ∈ M.iota (fV x) →
      ∃ S ∈ N.iota x, mapSub N fV fD fL S = S'

/-- Embedding: injective on terms and on each edge kind, preserves endpoints,
and sends each internal to an internal of the image term (the image itself must
be an internal; the host may carry additional entries). -/
structure Embeds (X N : Net Name) : Type where
  hV : Name → Name
  hD : Name → Name
  hL : Name → Name
  mapsV : ∀ x, x ∈ X.V → hV x ∈ N.V
  injV : ∀ x y, x ∈ X.V → y ∈ X.V → hV x = hV y → x = y
  mapsED : ∀ e, e ∈ X.ED → hD e ∈ N.ED
  injD : ∀ e e', e ∈ X.ED → e' ∈ X.ED → hD e = hD e' → e = e'
  mapsEL : ∀ e, e ∈ X.EL → hL e ∈ N.EL
  injL : ∀ e e', e ∈ X.EL → e' ∈ X.EL → hL e = hL e' → e = e'
  endD_pres : ∀ e, e ∈ X.ED → N.endD (hD e) = (X.endD e).map hV
  endL_pres : ∀ e, e ∈ X.EL → N.endL (hL e) = (X.endL e).map hV
  iota_pres : ∀ x S, x ∈ X.V → S ∈ X.iota x → mapSub X hV hD hL S ∈ N.iota (hV x)

/-- A network is constructible if it is isomorphic to the endpoint of some
legal derivation from the empty network. -/
def Constructible (N : Net Name) : Prop :=
  ∃ π N', HasDerivation π N' ∧ Nonempty (Iso N' N)

/-- A structure is embeddable if it embeds into some constructible network. -/
def Embeddable (X : Net Name) : Prop :=
  ∃ N, Constructible N ∧ Nonempty (Embeds X N)

/-- `MinRawLength X n`: `n` is the minimum raw derivation length among all
hosts of `X`. -/
def MinRawLength (X : Net Name) (n : Nat) : Prop :=
  (∃ π N, HasDerivation π N ∧ π.length = n ∧ Nonempty (Embeds X N)) ∧
  (∀ π' N', HasDerivation π' N' → Nonempty (Embeds X N') → n ≤ π'.length)

/-- Number of terms with empty internal set. -/
def emptyInternalCount (X : Net Name) : Nat :=
  (X.V.filter (fun x => decide (X.iota x = []))).length

/-- Number of internal entries. -/
def internalCount (X : Net Name) : Nat :=
  (X.V.map (fun x => (X.iota x).length)).sum

/-- The closed form `⌈k/2⌉ + |E_L| + Σ|ι|`. -/
def closedForm (X : Net Name) : Nat :=
  (emptyInternalCount X + 1) / 2 + X.EL.length + internalCount X

/-! ### Statements corresponding to the four results

  The proofs are deliberately left as `sorry`: this repository has not yet
  formalized them.  Do not cite `lean/` as machine-checked.
-/

/-- **R1**, characterization: a finite network is constructible iff (a) the
difference edges match exactly the terms without internals, (b) every internal
contains an edge, and (c) membership is acyclic. -/
theorem characterization (N : Net Name) (h : WF N) :
    Constructible N ↔ Matching N ∧ InternalsHaveEdges N ∧ Acyclic N := by
  sorry

/-- Applicability of an operation instance at `N`. -/
def Applicable (N : Net Name) (op : Op Name) : Prop := ∃ N', ValidStep N op N'

/-- Two distinct non-`D₁` instances commute unless they are two reuses that
block one another symmetrically. -/
def Commutes (N : Net Name) (op1 op2 : Op Name) : Prop :=
  ∀ N1 N2, ValidStep N op1 N1 → ValidStep N op2 N2 →
    (∃ M1 M2, ValidStep N1 op2 M1 ∧ ValidStep N2 op1 M2 ∧ Nonempty (Iso M1 M2)) ∨
    ((¬ ∃ M, ValidStep N1 op2 M) ∧ (¬ ∃ M, ValidStep N2 op1 M))

/-- The symmetric blocking relation between two reuse instances. -/
def BlocksPair (N : Net Name) (op1 op2 : Op Name) : Prop :=
  ∃ S t S' t', op1 = .rReuse S t ∧ op2 = .rReuse S' t' ∧
    cl N S' t ∧ cl N S t'

/-- **R2**, commutation including the symmetric blocking condition. -/
theorem commutation (N : Net Name) (op1 op2 : Op Name)
    (h1 : Applicable N op1) (h2 : Applicable N op2)
    (hne : op1 ≠ op2) (hnd1 : op1 ≠ .d1) (hnd2 : op2 ≠ .d1) :
    BlocksPair N op1 op2 ∨ Commutes N op1 op2 := by
  sorry

/-- **R3/R4**, witness and closed form: every embeddable structure has a host
whose raw derivation length attains the closed form. -/
theorem witness_and_closed_form (X : Net Name) (h : Embeddable X) :
    ∃ N, Constructible N ∧ Nonempty (Embeds X N) ∧
      (∃ π, HasDerivation π N ∧ π.length = closedForm X) := by
  sorry

/-- **R4**, minimum raw length is the closed form. -/
theorem cost_closed_form (X : Net Name) (n : Nat) (h : MinRawLength X n) :
    n = closedForm X := by
  sorry

/-- Structural remark: the class is not extensional, so it is not the class of
hereditarily finite sets and Mostowski's collapse does not apply directly. -/
theorem not_extensional :
    ∃ N : Net Name, WF N ∧ ∃ x y, x ∈ N.V ∧ y ∈ N.V ∧ x ≠ y ∧
      (∀ z, mem N z x ↔ mem N z y) := by
  sorry

end DLR
