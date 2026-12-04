-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Record

import ViveProofs.Wire.Decimal

namespace ViveProofs.Packages.Codec
open Lean
open scoped Vive.Compiler.Package.WordCodec

instance : Roundtrip UInt8 where
  restored x := by
    change ((do
      unless x.toNat < 256 do throw "integer outside its encoded width"
      return x.toNat) : Except String Nat).map UInt8.ofNat = _
    have h : x.toNat < 256 := UInt8.toNat_lt _
    simp [h,Except.pure,pure,bind,Except.bind,Except.map,UInt8.ofNat_toNat]

instance : Roundtrip UInt32 where
  restored x := by
    change ((do
      unless x.toNat < 2^32 do throw "integer outside its encoded width"
      return x.toNat) : Except String Nat).map UInt32.ofNat = _
    have h := UInt32.toNat_lt x
    simp [h,Except.pure,pure,bind,Except.bind,Except.map,UInt32.ofNat_toNat]

instance : Roundtrip (Fin n) where
  restored x := by
    change (if h : x.val < n then Except.ok (⟨x.val,h⟩ : Fin n) else .error "index outside its encoded width") = _
    rw [dif_pos x.isLt]
instance : Roundtrip UInt64 where
  restored w := by
    change Vive.Compiler.Package.WordCodec.read (.str (toString w.toNat)) = _
    have dec : (toString w.toNat).toNat? = some w.toNat := (Wire.Numeral.rendered w.toNat).parse
    have lt : w.toNat < UInt64.size := UInt64.toNat_lt w
    simp only [Vive.Compiler.Package.WordCodec.read,dec,if_pos lt]
    simp

end ViveProofs.Packages.Codec
