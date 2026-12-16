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

/-- Resolve the declaration of a C lvalue. Direct and indirect
    formals must use the declared pointer form. A member inherits
    const qualification from its enclosing object. -/
def resolvePlace (form? : String → Option Declarations.Form) (w : Worker) : Place → Option Lvalue
  | .field p name => do
    let base ← resolvePlace form? w p
    let .record _ fs ← form? base.ty | none
    let f ← fs.find? (·.name == name)
    return ⟨f.type_,base.constant⟩
  | p => (Variable.lookup? w.vars p).map fun v => ⟨v.ty,v.constant⟩

def binding (reg : Registry) (w : Worker) :=
  resolvePlace (fun name => (Declarations.lookup reg name).map (·.form)) w

/-- A resolved top-level lvalue is present in the parsed declaration
    order and has the recorded type and qualification. -/
theorem declared (h : resolvePlace form? w p = some ty) (root : ¬(p matches .field ..)) :
    ∃ v ∈ w.vars, v.place = p ∧ v.ty = ty.ty ∧ v.constant = ty.constant := by
  unfold resolvePlace at h
  split at h <;> try contradiction
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some'.mp h
  unfold Variable.lookup? Place.whole? at hit
  split at hit <;> try contradiction
  all_goals
    obtain ⟨found,ptr⟩ := Option.filter_eq_some.mp hit
    have id := List.find?_some found
    simp only [beq_iff_eq] at id ptr
    exact ⟨v,List.mem_of_find?_eq_some found,by simp [Variable.place,id,ptr],rfl,rfl⟩

end Vive.C.Objects
