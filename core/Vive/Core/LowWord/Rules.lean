-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.LowWord
open IR (Arg Bin)

-- Lean 4.19 parses this natural literal from decimal each time it
-- appears in generated C. Share one value across word-width tests.
@[noinline] private def word32Size := UInt32.size
@[csimp] private theorem word32Size_eq : UInt32.size = word32Size := rfl

def modular : Bin → Bool
  | .add | .sub | .mul | .xor | .band | .bor => true
  | _ => false

/-- A bounded bitwise result fits even when its destination is a full word. -/
@[inline] def bitwise32 (fits : Arg → Bool) (op : Bin) (x y : Arg) : Bool :=
  match op with
  | .band => fits x || fits y
  | .bor | .xor => fits x && fits y
  | _ => false

def signedLow : Bin → Bool
  | .ashr .u8 | .ashr .u16 | .ashr .u32 => true
  | _ => false

def smallMask : Arg → Bool
  | .lit x => x.toNat < UInt32.size
  | _ => false

def masked : Bin → Arg → Arg → Bool
  | .band, a, b => smallMask a || smallMask b
  | _, _, _ => false

end Vive.Core.LowWord
