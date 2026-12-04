-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Destructors
import Vive.C.Resources.Plan
import Vive.C.Resources.Threaded.Parser

/-! Link a destructor's ordered operations to their exact typedefs.
Every child call must take the address of a member of the
function's pointee and target a destructor of that member type. -/
namespace Vive.C.Resources

structure Registry where
  types : Types := []
  functions : List (Function × Location) := []
  walkers : List (Threaded.Program × Location) := []
  walker : Option (String × Nat) := none

def read (texts : List String) : Registry :=
  let parts := locate texts
  {types := parts.filterMap fun (ts,_) => typedef ts
   functions := parts.filterMap fun (ts,loc) => (destructor ts).map (·,loc)
   walkers := parts.filterMap fun (ts,loc) => (Threaded.parse ts).map (·,loc)}

def Registry.findWalker? (r : Registry) (name : String) := r.walkers.find? (·.1.name == name)

theorem walker_issued (texts name) : (read texts).findWalker? name = Threaded.read texts name := rfl

def Registry.find? (r : Registry) (name : String) := r.functions.find? (·.1.name == name)

private abbrev Link := String → String → Option Plan

private def memberPlan (link : Link) (types : List String) (origin : Nat) (base : String) (item : FieldCall) := do
  guard (item.base = base ∧ origin ≤ item.position)
  let pos := item.position - origin
  let child ← link (← types[pos]?) item.callee
  return Plan.field pos child

def armAt (position : Nat) : List (List String) → Nat → Option (Nat × List String)
  | [],_ => none
  | ts :: more,i => if position < i+ts.length then some (i,ts) else armAt position more (i+ts.length)

private def switchPlan (link : Link) (types : List (List String)) (arms : List Arm) :=
  arms.foldrM (fun arm (tail : Plan) => do
    let first ← arm.calls.head?
    let (offset,fields) ← armAt first.position types 0
    let program ← arm.calls.foldlM (fun (head : Plan) call =>
      (memberPlan link fields offset "p" call).map head.followedBy) .done
    return program.arm arm.tag offset tail) .done

def Registry.active (r : Registry) (method : String) (key : Nat) :=
  r.walker.any fun (name,count) => name == method && key < count

def Registry.resolve (r : Registry) : Nat → String → String → Option Plan
  | _, "vv_owner","vv_owner_drop" => some .owner
  | n+1,ty,callee => do
    let (f,_) ← r.find? callee
    guard (f.pointee = ty)
    if let [.walk method index param] := f.body then
      guard (param = f.parameter ∧ r.active method index)
      return .link index
    if let [.store k body] := f.body then
      guard (ty = k.cType ∧ f.parameter = "p")
      match body with
      | none => return .store k none .done
      | some call => return .store k (some call.cast) (← r.resolve n call.cast call.callee)
    match ← r.types.lookup ty with
    | .cell _ =>
      guard (f.parameter = "p")
      let [.cell call] := f.body | none
      match call with
      | none => return .cell none .done
      | some c => return .cell (some c.cast) (← r.resolve n c.cast c.callee)
    | .product fields =>
      f.body.foldlM (fun (plan : Plan) item => do
        let .field call := item | none
        return plan.followedBy (← memberPlan (r.resolve n) fields 0 f.parameter call)) .done
    | .nullable fields =>
      let [.nullable path tag calls] := f.body | none
      guard (f.parameter = "p")
      let active ← calls.foldlM (fun (head : Plan) call =>
        (memberPlan (r.resolve n) fields 0 "p" call).map head.followedBy) .done
      return .nullable path tag active
    | .tagged _ arms =>
      if f.body.isEmpty then return .done
      let [.cases clauses] := f.body | none
      guard (f.parameter = "p")
      switchPlan (r.resolve n) arms clauses
    | .array count elem =>
      if f.body.isEmpty then return .done
      let [.reverse base len fn] := f.body | none
      guard (base = f.parameter ∧ len = count)
      return .repeat len (← r.resolve n elem fn)
  | _,_,_ => none

def Registry.plan (r : Registry) := r.resolve r.functions.length

def Issued (texts : List String) (part : Scalar.Tokens) :=
  ∃ block ∈ texts, ∃ text ∈ fragments block, ∃ xs ys, Scalar.Lexer.tokenize text = some (xs ++ part ++ ys)

theorem type_issued (hit : (read texts).types.lookup alias = some ty) :
    ∃ part, Issued texts part ∧ typedef part = some (alias,ty) := by
  obtain ⟨xs,ys,split_,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (alias,ty) ∈ (read texts).types := by rw [split_]; simp
  obtain ⟨⟨p,k⟩,member,got⟩ := List.mem_filterMap.mp mem
  exact ⟨p,included (in_section (located member)),got⟩

theorem function_issued (hit : (f,k) ∈ (read texts).functions) :
    ∃ part, Location.get? texts k = some part ∧ Issued texts part ∧ ∃ rest, part = f.header ++ rest ∧ Destructors.Sequence action rest f.body [.symbol "}"] := by
  obtain ⟨⟨p,loc⟩,member,got⟩ := List.mem_filterMap.mp hit
  change (destructor p).map (·,loc) = some (f,k) at got
  obtain ⟨_,parsed,same⟩ := Option.map_eq_some'.mp got
  cases same
  exact ⟨p,located member,included (in_section (located member)),Destructors.consumed parsed⟩

theorem body_issued (hit : (read texts).find? name = some (f,k)) :
    ∃ part, Location.get? texts k = some part ∧ Issued texts part ∧ ∃ rest, part = f.header ++ rest ∧ Destructors.Sequence action rest f.body [.symbol "}"] :=
  function_issued (List.mem_of_find?_eq_some hit)

end Vive.C.Resources
