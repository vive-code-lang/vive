-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Arithmetic

namespace Vive.Compiler.Correspondence.Word
open Vive.Compiler.Correspondence

/-- Exact arithmetic for an ordinary operator and arithmetic modulo 2^64 for
    a wrapping operator. These functions work on the unsigned natural values. -/
def arithmetic (k : Arithmetic) (wrap : Bool) (x y : UInt64) : Option UInt64 :=
  if wrap then some (UInt64.ofNat (k.modular x y))
  else if k.fits x y then some (UInt64.ofNat (k.exactValue x y))
  else none

def shiftLeft (wrap : Bool) (x y : UInt64) : Option UInt64 :=
  if wrap then some (UInt64.ofNat (x.toNat * 2^(y.toNat % 64)))
  else if y.toNat < 64 ∧ x.toNat * 2^y.toNat < 2^64 then
    some (UInt64.ofNat (x.toNat * 2^y.toNat))
  else none

def shiftRight (wrap : Bool) (x y : UInt64) : Option UInt64 :=
  if wrap then some (UInt64.ofNat (x.toNat / 2^(y.toNat % 64)))
  else if y.toNat < 64 then some (UInt64.ofNat (x.toNat / 2^y.toNat))
  else none

/-- The value or ordinary refusal of a Surface word operator. Division refuses
    on zero in either mode. A wrapping shift reduces its count modulo 64. -/
def applyWord (token : String) (wrap : Bool) (x y : UInt64) : Option UInt64 :=
  match token with
  | "+" => arithmetic .add wrap x y
  | "+%" => arithmetic .add true x y
  | "-" => arithmetic .sub wrap x y
  | "-%" => arithmetic .sub true x y
  | "*" => arithmetic .mul wrap x y
  | "*%" => arithmetic .mul true x y
  | "/" => if y = 0 then none else some (UInt64.ofNat (x.toNat / y.toNat))
  | "%" => if y = 0 then none else some (UInt64.ofNat (x.toNat % y.toNat))
  | "&" => some (x &&& y)
  | "|" => some (x ||| y)
  | "^" => some (x ^^^ y)
  | "<<" => shiftLeft wrap x y
  | "<<%" => shiftLeft true x y
  | ">>" => shiftRight wrap x y
  | ">>%" => shiftRight true x y
  | _ => none

end Vive.Compiler.Correspondence.Word
