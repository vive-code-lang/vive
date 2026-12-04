-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Destructors
import Vive.C.Resources.Plan

/-! Link a destructor's ordered operations to their exact typedefs.
Every child call must take the address of a member of the
function's pointee and target a destructor of that member type. -/
namespace Vive.C.Resources

structure Registry where
  types : Types := []
  functions : List (Function × Location) := []

def read (texts : List String) : Registry :=
  let parts := locate texts
  ⟨parts.filterMap (fun (ts,_) => typedef ts),parts.filterMap fun (ts,k) => (destructor ts).map (·,k)⟩

def Registry.find? (r : Registry) (name : String) := r.functions.find? (·.1.name == name)

def Registry.resolve (r : Registry) : Nat → String → String → Option Plan
  | _, "vv_owner","vv_owner_drop" => some .owner
  | n+1,ty,callee => do
    let (f,_) ← r.find? callee
    guard (f.pointee = ty)
    if let [.store k body] := f.body then
      guard (ty = k.cType ∧ f.parameter = "p")
      match body with
      | none => return .store k none .done
      | some call => return .store k (some call.cast) (← r.resolve n call.cast call.callee)
    match ← r.types.lookup ty with
    | .product fields =>
      f.body.foldlM (fun (plan : Plan) item => do
        let .field base i fn := item | none
        guard (base = f.parameter)
        let child ← r.resolve n (← fields[i]?) fn
        return plan.followedBy (.field i child)) .done
    | .array count elem =>
      if f.body.isEmpty then return .done
      let [.reverse base len fn] := f.body | none
      guard (base = f.parameter ∧ len = count)
      return .repeat len (← r.resolve n elem fn)
  | _,_,_ => none

def Registry.plan (r : Registry) := r.resolve r.functions.length

def Issued (texts : List String) (part : Scalar.Tokens) :=
  ∃ text ∈ texts, ∃ xs ys, Scalar.Lexer.tokenize text = some (xs ++ part ++ ys)

theorem type_issued (hit : (read texts).types.lookup alias = some ty) :
    ∃ part, Issued texts part ∧ typedef part = some (alias,ty) := by
  obtain ⟨xs,ys,split_,_⟩ := List.lookup_eq_some_iff.mp hit
  have mem : (alias,ty) ∈ (read texts).types := by rw [split_]; simp
  obtain ⟨⟨p,k⟩,member,got⟩ := List.mem_filterMap.mp mem
  exact ⟨p,included (in_section (located member)),got⟩

theorem body_issued (hit : (read texts).find? name = some (f,k)) :
    ∃ part, Location.get? texts k = some part ∧ Issued texts part ∧ ∃ rest, part = f.header ++ rest ∧ Destructors.Sequence action rest f.body [.symbol "}"] := by
  obtain ⟨⟨p,loc⟩,member,got⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  change (destructor p).map (·,loc) = some (f,k) at got
  obtain ⟨_,parsed,same⟩ := Option.map_eq_some'.mp got
  cases same
  exact ⟨p,located member,included (in_section (located member)),Destructors.consumed parsed⟩

end Vive.C.Resources
