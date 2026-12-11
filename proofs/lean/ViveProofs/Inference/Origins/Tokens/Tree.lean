-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Formals
import ViveProofs.Parser.Path

/-! The leaves that can introduce or refer to a local variable in a Surface syntax tree are tokens of the same lexical stream. -/
namespace ViveProofs.Inference.Origins.Tokens

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

def Present (ts : Array Token) (t : Token) := t ∈ ts.toList ∧ validName t.text
def Held (ts : Array Token) (xs : List Token) := ∀ t ∈ xs, Present ts t
def LabelComponents (ts : Array Token) (xs : List Token) :=
  ∀ t ∈ xs, t ∈ ts.toList ∧ Vive.Identifier.valid t.text
def Pair (ts : Array Token) (k : Key) (t : Token) :=
  Present ts t ∧ ∃ use, Present ts use ∧ use.toSite.key = k ∧ use.text = t.text

theorem Present.self (h : Present ts t) : Pair ts t.toSite.key t := ⟨h,t,h,rfl,rfl⟩

theorem Held.lookup (h : Held ts bs) (source : n ∈ ts.toList) (hit : nearest bs n.text = some t) :
    Pair ts n.toSite.key t := by
  have name : t.text = n.text := by simpa using List.find?_some hit
  have binder := h t (List.mem_of_find?_eq_some hit)
  exact ⟨binder,n,⟨source,name ▸ binder.2⟩,rfl,name.symm⟩

theorem Held.add (scope_ : Held ts bs) (src : Present ts t) : Held ts (t :: bs) :=
  List.forall_mem_cons.mpr ⟨src,scope_⟩

theorem Held.addMany (h : Held ts bs) (args : Held ts ns.toList) : Held ts (extended bs ns) := by
  unfold extended
  apply List.foldlRecOn (motive := Held ts)
  · exact h
  intro prev before_ n seen
  unfold push
  split
  · exact before_
  · exact before_.add (args n seen)

mutual
  /-- The lexical variable and pattern tokens of an expression,
      including those in its retained task body. A qualified argument label
      retains each component and cannot resolve to a variable binding. -/
  inductive Term (ts : Array Token) : Expr → Prop where
    | literal : Term ts (.literal s n)
    | boolean : Term ts (.boolean s b)
    | reference (src : t ∈ ts.toList) : Term ts (.name t)
    | qualified (src : t ∈ ts.toList) (components : LabelComponents ts (x :: xs))
        (notName : ¬validName (ViveProofs.Parser.spelling t.text (x :: xs))) :
        Term ts (.name {t with text := ViveProofs.Parser.spelling t.text (x :: xs)})
    | unary (arg : Term ts x) : Term ts (.unary t x)
    | binary (lhs : Term ts x) (rhs : Term ts y) : Term ts (.binary t x y)
    | call (args : ∀ x ∈ xs, Term ts x) : Term ts (.call t xs)
    | field (root : Term ts x) : Term ts (.field x t)
    | index (root : Term ts x) (pos : Term ts i) : Term ts (.index x t i)
    | window (root : Term ts x) (lo : Term ts i) (hi : Term ts j) : Term ts (.window x t i j)
    | propagate (arg : Term ts x) : Term ts (.propagate t x)
    | matchValue (arg : Term ts x) (names : ∀ row ∈ rows, Held ts row.2.1.toList)
        (arms : ∀ row ∈ rows, Term ts row.2.2.2) : Term ts (.matchValue t x rows)
    | spawn (body : ∀ st ∈ xs, Action ts st) : Term ts (.spawn t xs)
    | awaitTask (arg : Term ts x) : Term ts (.awaitTask t x)

  /-- The declared names and all variable-bearing subterms of a
      statement are located in the same lexical stream. -/
  inductive Action (ts : Array Token) : Stmt → Prop where
    | bind (name : Present ts t) (arg : Term ts x) : Action ts (.bind t ann x)
    | assign (name : Present ts t) (arg : Term ts x) : Action ts (.assign t x)
    | assignField (name : Present ts t) (arg : Term ts x) : Action ts (.assignField t f x)
    | store (name : Present ts t) (pos : Term ts i) (value : Term ts x) : Action ts (.store t i x)
    | ret (val : Term ts x) : Action ts (.ret site (some x))
    | bare : Action ts (.ret site none)
    | branch (cond : Term ts x) (yes : ∀ st ∈ a, Action ts st) (no : ∀ st ∈ b, Action ts st) : Action ts (.branch x a b)
    | loop (cond : Term ts x) (body : ∀ st ∈ xs, Action ts st) : Action ts (.loop x xs)
    | count (index : Present ts t) (count : Term ts x) (body : ∀ st ∈ xs, Action ts st) : Action ts (.count t x xs)
    | transfer : Action ts (.transfer t)
    | matchValue (input : Term ts x) (names : ∀ row ∈ rows, Held ts row.2.1.toList)
        (arms : ∀ row ∈ rows, ∀ st ∈ row.2.2, Action ts st) : Action ts (.matchValue t x rows)
    | patternBind (names : Held ts ns.toList) (val : Term ts x) (body : ∀ st ∈ xs, Action ts st) :
        Action ts (.patternBind t ns x xs)
    | unpack (names : Held ts ns.toList) (val : Term ts x) : Action ts (.unpack t ns x)
    | capture (name : Present ts t) (val : Term ts x) : Action ts (.capture t x)
    | taskScope (body : ∀ st ∈ xs, Action ts st) : Action ts (.taskScope t xs)
    | usingOwner (name : Present ts n) (val : Term ts x) : Action ts (.usingOwner t n x)
end

theorem Term.name (p : Present ts t) : Term ts (.name t) := .reference p.1

abbrev Body (ts : Array Token) (xs : Array Stmt) := ∀ s ∈ xs, Action ts s
abbrev BodyList (ts : Array Token) (xs : List Stmt) := ∀ s ∈ xs, Action ts s

theorem Body.list (h : Body ts xs) : BodyList ts xs.toList := fun _ m => h _ (Array.mem_toList.mp m)

end ViveProofs.Inference.Origins.Tokens
