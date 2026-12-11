-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.LowWord
open IR (Arg Bin)

def names (i : Nat) : Arg → Bool
  | .reg j => i == j
  | .lit _ => false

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
  | .lit x => x.toNat < 2^32
  | _ => false

def masked : Bin → Arg → Arg → Bool
  | .band, a, b => smallMask a || smallMask b
  | _, _, _ => false

end Vive.Core.LowWord
