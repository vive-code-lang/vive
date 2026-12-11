-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format

/-! Raw IEEE encodings and operations that preserve the payload bits. -/
namespace Vive.IEEE

def Precision.fractionBits : Precision → Nat | .binary32 => 23 | .binary64 => 52
def Precision.exponentBits : Precision → Nat | .binary32 => 8 | .binary64 => 11
def Precision.width (p : Precision) := 1 + p.exponentBits + p.fractionBits
def Precision.bias (p : Precision) : Int := Int.ofNat (2^(p.exponentBits-1) - 1)
def Precision.unit (p : Precision) : Nat := 2^p.fractionBits
def Precision.special (p : Precision) : Nat := 2^p.exponentBits - 1
abbrev Raw (p : Precision) := BitVec p.width

def Precision.fields (p : Precision) (negative : Bool) (exponent fraction : Nat) : Raw p :=
  BitVec.ofNat p.width ((if negative then 2^(p.width-1) else 0) + exponent*p.unit + fraction)

def zero (p : Precision) (negative : Bool) : Raw p := p.fields negative 0 0
def infinity (p : Precision) (negative : Bool) : Raw p := p.fields negative p.special 0
def quietNaN (p : Precision) : Raw p := p.fields false p.special (p.unit/2)

def negate (p : Precision) (a : Raw p) : Raw p :=
  a ^^^ BitVec.ofNat p.width (2^(p.width-1))

end Vive.IEEE
