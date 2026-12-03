-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.History

/-!
# Return edges of a selected worker

Specialization can erase the refusal continuation of a local procedure
whose instructions only return success. In a selected graph, a completed
local reply is witnessed by a return instruction with that exit bit.
Native replies use the oracle and therefore admit both continuations.
-/
namespace Vive.Compiler.Correspondence.Marked
open Core Reference

abbrev Scope := Option Checked

def Scope.records (scope : Scope) := (scope.map (·.records)).getD []

def Scope.Includes (scope : Scope) (p : Checked) := scope = none ∨ scope = some p

private def present (q : CheckedProc) (bit : Bool) := q.code.any fun
  | .ret b => b == bit
  | _ => false

def Scope.possible (scope : Scope) (name : String) (bit : Bool) :=
  match scope.bind (·.findProc? name) with
  | none => true
  | some q => q.decl.nativeLeaf.isSome || present q bit

private def reached (q : CheckedProc) : Observation → Prop
  | .returned bit _ => present q bit
  | .request .. => True

private theorem Observes.reached (body : Observes p policy oracle q pc slots m h trace point n k) :
    reached q point := by
  induction body with
  | ret site =>
    obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp site
    exact Array.any_eq_true.mpr ⟨_,bound,by rw [eq]; simp⟩
  | request | release | text | item => trivial
  | jump _ _ ih | op _ _ _ ih | denied _ _ _ ih => exact ih
  | call _ _ _ _ _ _ _ ih | native _ _ _ _ _ _ ih => exact ih

variable {scope : Scope}

theorem Scope.localReply (scope_ : scope.Includes p) (found : Machine.findProc p name = .ok q)
    (ran : History p policy oracle q pc slots m h trace bit out n k) : scope.possible name bit := by
  rcases scope_ with rfl | rfl
  · rfl
  · have hit := Provider.resolved found
    have seen : present q bit := Observes.reached ran
    simp [possible,hit,seen]

theorem Scope.nativeReply (scope_ : scope.Includes p) (found : Machine.findProc p name = .ok q)
    (leaf : q.decl.nativeLeaf = some provider) : scope.possible name bit := by
  rcases scope_ with rfl | rfl
  · rfl
  · simp [possible,Provider.resolved found,leaf]

end Vive.Compiler.Correspondence.Marked
