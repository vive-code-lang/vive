-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Ambient.Formula.Source
import Vive.IEEE.Ambient.Formula.Meaning

/-!
# Provider interpretation of an ambient formula declaration

A call starts with the complete live input frame and the declared
number of vacant destinations. The input values remain in their
original positions through both exits. All result carriers are
published together on success. A preflight refusal preserves the
incoming slots and state. The Core heap is outside the effects of
these scalar queries.
-/

namespace Vive.Core.Reference.Ambient.Formula

open IEEE.Ambient (Port)
open IEEE.Ambient.Formula (Host)

def packed (ps : List Port) (xs : List UInt64) : List (Option Value) := (ps.zipWith box xs).map some

def resultSlots (ps : List Port) : Option (List UInt64) → List (Option Value)
  | none => List.replicate ps.length none
  | some xs => packed ps xs

def frame (op : IEEE.Ambient.Formula.Program) (args : List UInt64) (result : Option (List UInt64)) : Slots :=
  (packed op.inputs args ++ resultSlots op.outputs result).toArray

def oracle (host : Host σ) : Provider.Oracle σ
  | .ambient op, args, m, state, out, after =>
    ∃ program xs result, program? op = some program ∧ args = frame program xs none ∧
      program.Exec host xs state result after ∧ out = ⟨result.isSome,frame program xs result,m⟩
  | _, _, _, _, _, _ => False

end Vive.Core.Reference.Ambient.Formula
