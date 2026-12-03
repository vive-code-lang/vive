-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Instruction
import Vive.Core.Reference.Provider.Invocation

/-!
# Operational interpretation of a declared ambient primitive

An ambient procedure is a provider boundary in the checked graph.
Its input frame contains the ordered live arguments followed by a
single vacant result. The request carries their exact bits. An
ordinary return preserves every input and the Core heap, and fills
the result exactly on success. The environment can carry host state
across successive invocations.
-/

namespace Vive.Core.Reference.Ambient

open IEEE.Ambient

def instruction? : AmbientOp → Option Instruction
  | .fromI32 p => some (.fromInt p .i32)
  | .fromU32 p => some (.fromInt p .u32)
  | .fromI64 p => some (.fromInt p .i64)
  | .fromU64 p => some (.fromInt p .u64)
  | .convert src dst => some (.convert src dst)
  | .binary p op => some (.binary p op)
  | .compare p op => some (.compare p op)
  | .sqrt p => some (.sqrt p)
  | .fma p => some (.fma p)
  | .rint p => some (.rint p)
  | .truncI32 p => some (.truncate p .i32)
  | .truncU32 p => some (.truncate p .u32)
  | .truncI64 p => some (.truncate p .i64)
  | .truncU64 p => some (.truncate p .u64)
  | _ => none

def typeOf : Port → Ty
  | .word => .word
  | .fp p => .fp p

def box : Port → UInt64 → Value
  | .word, x => .word x
  | .fp p, x => .fp p (bits p x)

def unbox : Port → Value → Option UInt64
  | .word, .word x => some x
  | .fp p, .fp q x => if q = p then some (wordBits x) else none
  | _, _ => none

def inputs : List Port → List (Option Value) → Option (List UInt64)
  | [], [none] => some []
  | p::ps, (some v)::vs => do
    return (← unbox p v) :: (← inputs ps vs)
  | _, _ => none

def frame (op : Instruction) (args : List UInt64) (result : Option UInt64) : Slots :=
  ((op.inputs.zipWith box args).map some ++ [result.map (box op.output)]).toArray

def oracle (env : Environment σ) : Provider.Oracle σ
  | .ambient op, args, m, state, out, after =>
    ∃ instr xs result, instruction? op = some instr ∧ inputs instr.inputs args.toList = some xs ∧
      instr.Exec env xs state result after ∧ out = ⟨result.isSome, frame instr xs result, m⟩
  | _, _, _, _, _, _ => False

end Vive.Core.Reference.Ambient
