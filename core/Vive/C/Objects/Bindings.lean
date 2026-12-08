-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Worker
import Vive.C.Objects.Headers

namespace Vive.C.Objects
open Scalar (Place)
open Declarations (Registry)

structure Lvalue where
  ty : String
  constant : Bool
  deriving Repr, DecidableEq

private def variableAt (w : Worker) (id : String) (pointer : Bool) : Option Lvalue := do
  let var ← w.vars.find? (·.name == id)
  guard (var.pointer == pointer)
  return ⟨var.ty,var.constant⟩

/-- Resolve the declaration of a C lvalue. Direct and indirect
    formals must use the declared pointer form. A member inherits
    const qualification from its enclosing object. -/
def binding (reg : Registry) (w : Worker) : Place → Option Lvalue
  | .name id => variableAt w id false
  | .deref (.name id) => variableAt w id true
  | .field p name => do
    let base ← binding reg w p
    let .record _ fs := (← Declarations.lookup reg base.ty).form | none
    let (f,_) ← fs.zipIdx.find? fun (f,i) => f.hasName i name
    return ⟨f.type_,base.constant⟩
  | _ => none

private theorem variableAt_spec {id : String} (h : variableAt w id ptr = some info) :
    ∃ v ∈ w.vars, v.name = id ∧ v.pointer = ptr ∧ info = ⟨v.ty,v.constant⟩ := by
  obtain ⟨v,found,more⟩ := Option.bind_eq_some.mp h
  have same : v.name = id := by simpa using List.find?_some found
  by_cases actual : v.pointer = ptr
  · simp [guard,actual] at more
    exact ⟨v,List.mem_of_find?_eq_some found,same,actual,more.symm⟩
  · simp [guard,actual] at more
    cases more

/-- A resolved top-level lvalue is present in the parsed declaration
    order and has the recorded type and qualification. -/
theorem declared (h : binding reg w p = some ty) (root : ¬(p matches .field ..)) :
    ∃ v ∈ w.vars, v.place = p ∧ v.ty = ty.ty ∧ v.constant = ty.constant := by
  cases p with
  | name =>
    obtain ⟨v,at_,rfl,ptr,rfl⟩ := variableAt_spec h
    exact ⟨v,at_,by simp [Variable.place,ptr],rfl,rfl⟩
  | deref p =>
    cases p <;> try contradiction
    obtain ⟨v,at_,rfl,ptr,rfl⟩ := variableAt_spec h
    exact ⟨v,at_,by simp [Variable.place,ptr],rfl,rfl⟩
  | field => contradiction

end Vive.C.Objects
