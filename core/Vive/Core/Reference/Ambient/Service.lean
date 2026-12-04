-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Half

/-!
# Serving all declared single operations and formula calls

The declared operation chooses its provider protocol. A single
numerical instruction uses the strict numerical service; a compound
expression selects its formula style. Incoming Core slots are decoded
at their declared carriers before the shared host receives a request.
-/

namespace Vive.Core.Reference.Ambient

open IEEE.Ambient.Formula (Host)

def serve (host : Host σ) : Provider.Oracle σ := fun leaf =>
  match leaf with
  | .ambient op =>
    if (instruction? op).isSome then oracle (host.numeric .strictCall) leaf
    else if (Half.cast? op).isSome then Half.oracle host.binary16 leaf
    else Formula.oracle host leaf
  | _ => fun _ _ _ _ _ => False

theorem single (host : Host σ) (h : instruction? op = some instr) :
    serve host (.ambient op) = oracle (host.numeric .strictCall) (.ambient op) := by simp [serve,h]

theorem cast16 (host : Host σ) (h : Half.cast? op = some method) :
    serve host (.ambient op) = Half.oracle host.binary16 (.ambient op) := by
  have no : instruction? op = none := by cases op <;> first | rfl | contradiction
  simp [serve,no,h]

theorem formulas (host : Host σ) (h : Formula.program? op = some program) :
    serve host (.ambient op) = Formula.oracle host (.ambient op) := by
  have no : instruction? op = none := by cases op <;> first | rfl | contradiction
  have other : Half.cast? op = none := by cases op <;> first | rfl | contradiction
  simp [serve,no,other]

end Vive.Core.Reference.Ambient
