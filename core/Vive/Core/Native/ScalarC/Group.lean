-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import Vive.C.Scalar.Header.WordHelper
import Vive.Core.Native.ScalarC.Group.Routes
import Vive.Core.Native.ScalarC.Low

/-!
# Translation validation of a closed group of scalar C functions

Discovery follows pairs of source procedure names and actual C call
symbols, allowing recursive calls and specialized worker names. The
certificate checks every labeled block, every call's argument route,
and every continuation corresponding to a callee return. Input
retention is checked on the underlying Core before certifying calls.
-/
namespace Vive.Core.Native.ScalarC.Group
open Vive.C.Scalar
open Vive.Analysis.Reachable
variable {p : Checked} {texts : List String}

private def Member.children (f : Member p texts) : List Key :=
  f.pcs.filterMap fun pc => do
    let .step (.call name ..) .. ← f.proc.code[pc]? | none
    let .call site ← f.worker.fetch (C.label pc) | none
    guard (!((p.findProc? name).any (·.decl.nativeLeaf.isSome)))
    return (name,site.symbol)

def gather (p : Checked) (texts : List String) (name symbol : String)
    (index : Worker.Index texts := DefinitionIndex.prepare Parser.parseWorker texts) : Result (List (Member p texts)) := do
  let get := fun key => member p texts key index
  let keys ← reachableFromRoots [(name,symbol)] (fun k => (get k).map Member.children)
  keys.mapM get

private def seeds (members : List (Member p texts)) : List Transfers.Formal :=
  let called := members.flatMap Member.children
  members.flatMap fun f => if f.key ∈ called then
    f.worker.params.zipIdx.filterMap fun (v,j) => if v.pointer then none else some (f.key.1,j)
    else []

private def retention (p : Checked) (needed : List Transfers.Formal) : Result (Transfers.Retention p needed) :=
  match h : reachableFromRoots needed (Transfers.children p) with
  | .ok claims => .ok ⟨claims,h⟩
  | .error why => .error why

variable {notes : Typing.Notes} {claims : List Transfers.Formal} {members : List (Member p texts)}

inductive Rule (notes : Typing.Notes) (claims : List Transfers.Formal) (members : List (Member p texts)) :
    Member p texts → Nat → Instr → Block → Prop where
  | scalar {f : Member p texts} {block : Block} (h : Workers.Rule f.proc pc f.worker f.pcs ins block) : Rule notes claims members f pc ins block
  | call (b : Bridge p texts) (known : b.callee ∈ members) (valid : b.Valid notes claims types) :
      Rule notes claims members b.caller b.pc (.step (.call b.callee.key.1 types b.args []) b.yes b.no) (.call b.site)

/-- A separately checked instruction at a foreign boundary. -/
abbrev Extra (p : Checked) (texts : List String) := Typing.Notes → Member p texts → Nat → Instr → Block → Prop
abbrev Closed : Extra p texts := fun _ _ _ _ _ => False
abbrev Reader (e : Extra p texts) :=
  ∀ notes f pc i b, Result (Option (PLift (e notes f pc i b)))

abbrev Point (notes : Typing.Notes) (claims : List Transfers.Formal) (members : List (Member p texts))
    (f : Member p texts) (pc : Nat) (e : Extra p texts := Closed) :=
  ∃ i block, f.proc.code[pc]? = some i ∧ f.worker.fetch (C.label pc) = some block ∧
    (Rule notes claims members f pc i block ∨ e notes f pc i block)

private def checkCall (notes : Typing.Notes) (claims : List Transfers.Formal) (members : List (Member p texts))
    (f : Member p texts) (pc : Nat) (site : Invocation) (name : String) (types : List Ty) (args : List Nat) (yes no : Nat) :
    Result (PLift (Rule notes claims members f pc (.step (.call name types args []) yes no) (.call site))) := do
  match found : members.find? (·.key == (name,site.symbol)) with
  | none => throw s!"{f.key.1}:{pc}: missing called C worker {site.symbol}"
  | some child =>
    let b : Bridge p texts := ⟨f,pc,child,args,site,yes,no⟩
    match b.validate notes claims types with
    | .isTrue valid =>
      have key : child.key = (name,site.symbol) := by simpa using List.find?_some found
      have named : child.key.1 = name := congrArg Prod.fst key
      return ⟨named ▸ Rule.call b (List.mem_of_find?_eq_some found) valid⟩
    | .isFalse _ => throw s!"{f.key.1}:{pc}: unproved transfer to {child.key.1} or its return edges"

private def inspect (notes : Typing.Notes) (claims : List Transfers.Formal) (members : List (Member p texts))
    (f : Member p texts) (plan : Workers.Bounds f.proc) (pc : Nat) (i : Instr) (body : Block) : Result (PLift (Rule notes claims members f pc i body)) :=
  match i,body with
  | .step (.call n ts args []) y z,.call site => checkCall notes claims members f pc site n ts args y z
  | ins,block =>
    match Workers.checkRule plan pc f.worker f.pcs ins block with
    | some h => .ok ⟨.scalar h.down⟩
    | none => .error s!"{f.key.1}:{pc}: unproved C block or successor"

private def checkPoint {e : Extra p texts} (read : Reader e) (notes : Typing.Notes) (claims : List Transfers.Formal) (members : List (Member p texts))
    (f : Member p texts) (plan : Workers.Bounds f.proc) (pc : Nat) : Result (PLift (Point notes claims members f pc e)) :=
  match a : f.proc.code[pc]?, b : f.worker.fetch (C.label pc) with
  | some i,some block => do
    if let some proof ← read notes f pc i block then return ⟨i,block,a,b,.inr proof.down⟩
    let plain ← inspect notes claims members f plan pc i block
    return ⟨i,block,a,b,.inl plain.down⟩
  | _,_ => .error s!"{f.key.1}:{pc}: missing worker block"

abbrev Member.Projection (f : Member p texts) := {c : Low.Certificate f.proc f.worker // c.pcs = f.pcs}

/-- A group exposes its exact root frame. For a nested leaf only the
    formal positions pass back to the caller. An isolated projected
    root has its own certificate in the individual worker reader. -/
def Member.projected? (f : Member p texts) (root : Key) : Option f.Projection :=
  if f.key == root || Workers.hasCalls f.proc || !f.worker.locals.any (·.ty == .u32) then none
  else (Low.certifyAt f.proc f.worker f.pcs).toOption

private def checkBody {e : Extra p texts} (read : Reader e) (root : Key) (notes : Typing.Notes)
    (claims : List Transfers.Formal) (members : List (Member p texts)) (f : Member p texts) :
    Result (PLift (f.projected? root = none → ∀ pc ∈ f.pcs, Point notes claims members f pc e)) :=
  match f.projected? root with
  | some _ => .ok ⟨fun no => by cases no⟩
  | none => do
    let blocks ← Workers.each (checkPoint read notes claims members f (Workers.bounds f.proc)) f.pcs
    return ⟨fun _ => blocks.down⟩

structure Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes)
    (extra : Extra p u.definitions := Closed) where
  members : List (Member p u.definitions)
  root : Member p u.definitions
  first : root ∈ members
  requested : root.key = (name,symbol)
  retains : Transfers.Retention p (seeds members)
  blocks : ∀ f ∈ members, f.projected? (name,symbol) = none → ∀ pc ∈ f.pcs, Point notes retains.claims members f pc extra
  helpers : ∀ f ∈ members, WordHelper.Linked u.declarations f.worker.helpers

def inspectUnitWith (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes)
    {e : Extra p u.definitions} (read : Reader e)
    (index : Worker.Index u.definitions := DefinitionIndex.prepare Parser.parseWorker u.definitions) :
    Result (Image p name symbol u notes e) := do
  let members ← gather p u.definitions name symbol index
  match h : members.find? (·.key == (name,symbol)) with
  | none => throw s!"missing root worker '{name}'"
  | some root =>
    let r ← retention p (seeds members)
    let blocks ← Workers.each (checkBody read (name,symbol) notes r.claims members) members
    if links : ∀ f ∈ members, WordHelper.Linked u.declarations f.worker.helpers then
      return ⟨members,root,List.mem_of_find?_eq_some h,by simpa using List.find?_some h,r,blocks.down,links⟩
    throw s!"'{name}' requires a matching signed shift definition"

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) (notes : Typing.Notes) :
    Result (Image p name symbol u notes) :=
  inspectUnitWith p name symbol u notes (fun _ _ _ _ _ => .ok none)

end Vive.Core.Native.ScalarC.Group
