-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Grants.Received
import Vive.Compiler.Correspondence.Framed.Indexed.Residents.Check

/-! Recover a sequence grant's source from its parent expression.
    Each indexed selector has its own observed operand and a loan
    from the preceding resident. The last cell supplies a reference
    or its declared member to the grant. -/
namespace Vive.Compiler.Correspondence.Framed.Grants
open Core
open Indexed (Index PathRead)
open Indexed.Residents (Copy)

private def coordinates : (es : List Surface.Expr) → List Windows.Coordinate →
    Result {cs : List Windows.Coordinate // cs.map Windows.Coordinate.expr = es}
  | [],[] => .ok ⟨[],rfl⟩
  | e::es,v::vs => do
    let cs ← coordinates es vs
    return ⟨{v with expr:=e} :: cs.val,by simp [cs.property]⟩
  | _,_ => .error "different grant subscripts"

structure PlaceRead (scope : PlaceScope) (expr : Surface.Expr) (input : NamedInput) extends PathRead where
  authored : path.rebuild = parent expr
  lexical : names = scope.names
  begin_ : first = input.first

def readPath (scope : PlaceScope) (expr : Surface.Expr) (input : NamedInput) (grant : Grant) :
    Result (PlaceRead scope expr input) :=
  match h : Framed.PlacePath.parse (parent expr) grant.windowRoot? with
  | some path => do
    let coords ← coordinates path.coordinates grant.indices
    let search := PathRead.mk path scope.names coords.val coords.property input.actual input.ready input.first
    return ⟨search,Framed.PlacePath.exact h,rfl,rfl⟩
  | none => .error "missing sequence grant path"

abbrev Coincides (copy : Copy) (slot : Nat) (path : Core.PlacePath) :=
  copy.src = slot ∧ (copy.path = path ∨ (path = {} ∧ copy.path = ⟨true,[]⟩))

structure Traversal (x : PathRead) (p : Frame.Order.Program) (q : CheckedProc) (stop slot : Nat) (path : Core.PlacePath) where
  first : Index
  rest : List Index
  src : Nat
  ty : Ty
  leaf : Ty
  copy : Copy
  syntax_ : (first :: rest).map Index.syntax = x.selectors
  coords : ∀ i ∈ first::rest, i.coordinate.Known p.script i.value
  origin : Indexed.Residents.Origin x p q first.value.ready src
  shape : (FieldLoan.owner (Indexed.Views.kind q src)).2 = ty
  route : Indexed.Residents.Route p q stop leaf copy ty src first rest
  at_ : Coincides copy slot path

private def traverse (x : PathRead) (sites : Indexed.Sites p q)
    (stop slot : Nat) (path : Core.PlacePath) :
    Result (Traversal x p q stop slot path) := do
  let ⟨xs,exact_,coords⟩ ← Indexed.resolve p.script x.selectors
  match xs,exact_,coords with
  | [],_,_ => throw "missing first grant subscript"
  | first::rest,labels,coords =>
    let base ← Indexed.Residents.origin x p q sites first.value.ready
    let ty := (FieldLoan.owner (Indexed.Views.kind q base.val)).2
    let fields := (rest.getLast?.getD first).fields
    let (_,leaf) ← FieldProjection.resolve p.graph.records q.decl.layoutSite (Indexed.Views.kind q slot) fields
    let grant ← Indexed.Residents.traverse p q sites stop leaf ty base.val first rest
    if same : Coincides grant.val slot path then
      return ⟨first,rest,base.val,ty,leaf,grant.val,labels,coords,base.property,rfl,grant.property,same⟩
    throw "different terminal sequence loan"

def CarrierOf (scope : PlaceScope) (e : Surface.Expr) (i : NamedInput) (p : Frame.Order.Program) (q : CheckedProc)
    (stop slot : Nat) (path : Core.PlacePath) :=
  (lexicalPath? p scope e).isNone = true → Nonempty (Received e i p q stop slot path) ∨
    Nonempty (Opened scope e i p q stop slot path) ∨ ∃ x : PlaceRead scope e i, Nonempty (Traversal x.toPathRead p q stop slot path)

def source (scope : PlaceScope) (e : Surface.Expr) (i : NamedInput) (grant : Grant)
    (sites : Indexed.Sites p q) (stop slot : Nat) (path : Core.PlacePath) :
    Result (PLift (CarrierOf scope e i p q stop slot path)) := do
  if direct : (lexicalPath? p scope e).isNone then
    let literal := literalSource (parent e) grant || (listSize? (parent e)).isSome
    if !literal && (producer? (parent e)).isSome then
      let r ← received e i p q stop slot path
      return ⟨fun _ => .inl ⟨r⟩⟩
    -- A descriptor lookup records its index in the cell read. The grant
    -- keeps its result from that opening through the invocation.
    let descriptor := grant.indices.isEmpty &&
      (parent e matches .index .. || (parent e matches .field ..) && (memberFields? e).isSome)
    if literal || descriptor || (fullMember? e i).isSome || Surface.Frame.clipped (parent e) || (rawSequence? p scope e).isSome then
      let r ← opened scope e i sites.pcs stop slot path
      return ⟨fun _ => .inr (.inl ⟨r⟩)⟩
    let x ← readPath scope e i grant
    let ok ← traverse x.toPathRead sites stop slot path
    return ⟨fun _ => .inr (.inr ⟨x,⟨ok⟩⟩)⟩
  else return ⟨fun no => (direct no).elim⟩

end Vive.Compiler.Correspondence.Framed.Grants
