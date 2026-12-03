-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Series.Source

/-! Every observed request or return belongs to one piece of the
ordered source. Each preceding piece reaches its join and supplies
the exact bindings of the next. The induction follows the source
list, without duplicating the proof of its tail for each earlier path. -/
namespace Vive.Compiler.Correspondence.Marked.Series
open Core Reference Body
variable {policy : RunPolicy}

inductive Performs (point : Observation) : List Procedure → Slots → List Exchange → Prop where
  | final (done : Procedure.Conforms body ⟨slots,calls⟩ point) : Performs point (body :: xs) slots calls
  | next (arrived : Evaluates ⟨slots,before ++ tail⟩ body.script before (.again values))
      (ready : Fits ⟨slots,before ++ tail⟩ values start) (after_ : Performs point xs start tail) :
      Performs point (body :: xs) slots (before ++ tail)

inductive CheckedPieces (scope : Scope) (q : CheckedProc) : Nat → List Procedure → Prop where
  | last (check : PhaseCheck scope q pc [] none (body.script.protocol body.ports 0)) :
      CheckedPieces scope q pc [body]
  | link (check : PhaseCheck scope q pc [] (some (.recurrent dest {})) (body.script.protocol body.ports 0))
      (more : CheckedPieces scope q dest rest) : CheckedPieces scope q pc (body :: rest)

theorem CheckedPieces.performs (parts : CheckedPieces scope q pc bodies) (included : scope.Includes p)
    (width : slots.size = q.decl.slots.length)
    (path : Observes p policy oracle q pc slots m h calls point n k) :
    Performs point bodies slots calls := by
  induction parts generalizing slots m h calls with
  | last check =>
    rcases check.passes included width (by simp [EmptyAt]) path with done | ⟨_,no,_⟩
    · exact .final (Procedure.conforms _ done)
    · contradiction
  | link check more ih =>
    rcases check.passes included width (by simp [EmptyAt]) path with done | ⟨head,hit,move⟩
    · exact .final (Procedure.conforms _ done)
    · cases Option.some.inj hit
      obtain ⟨_,_,_,_,_,_,rfl,step,_,fit,size,_,later⟩ := move
      exact .next (reached step) fit (ih size later)

end Vive.Compiler.Correspondence.Marked.Series
