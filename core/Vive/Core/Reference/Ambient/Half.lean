-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Half
import Vive.Core.Reference.Ambient.Formula.Oracle

/-!
# Source provider for a declared ambient binary16 cast

The declaration chooses a direction and an evaluation policy. The
live argument and vacant output form the entire input frame. A
successful reply publishes the raw encoding at the output position,
and a refusal preserves the input tuple and reference memory.
-/

namespace Vive.Core.Reference.Ambient.Half

open IEEE.Ambient.Half (Cast Policy Backend)
open Formula (packed resultSlots)

def policy : CastEvaluation → Policy
  | .strict => .strict
  | .driverInline => .driver

def cast? : AmbientOp → Option Cast
  | .fromBinary16Bits p => some (.widen (policy p))
  | .toBinary16Bits p => some (.narrow (policy p))
  | _ => none

def frame (op : Cast) (args : List UInt64) (result : Option (List UInt64)) : Slots :=
  (packed op.inputs args ++ resultSlots op.outputs result).toArray

def oracle (backend : Backend σ) : Provider.Oracle σ
  | .ambient op, args, m, state, out, after =>
    ∃ c xs ys, cast? op = some c ∧ args = frame c xs none ∧ c.Exec backend xs state ys after ∧
      out = ⟨ys.isSome,frame c xs ys,m⟩
  | _, _, _, _, _, _ => False

end Vive.Core.Reference.Ambient.Half
