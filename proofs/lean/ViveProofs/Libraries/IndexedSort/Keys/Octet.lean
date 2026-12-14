-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Integer
import ViveProofs.Arithmetic.Typed

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)

namespace Keys.Octet

def code := Integer.code IntDomain.octet.rep

theorem loaded (h : Loaded (.scalar .octet) x) : ∃ b, x = .octet b := by
  obtain ⟨bs,off,h⟩ := h
  obtain ⟨_,typed,_⟩ := ObjectCodec.read_carrier h
  cases typed with
  | int kind _ _ _ =>
    cases Option.some.inj kind
    exact ⟨_,rfl⟩

theorem bits (x : UInt8) : Integer.bits IntDomain.octet.rep (.octet x) = x.toUInt64 := by
  change intWord (IntDomain.octet.rep.decode x.toUInt64) = x.toUInt64
  rw [IntDomain.decode_octet,← UInt8.toNat_toUInt64]
  exact (Arithmetic.count_word _).2

theorem means (body : Body q code 4) :
    Means p q (.scalar .octet) (integerOrder IntDomain.octet.rep) := by
  intro pol m x y a b
  obtain ⟨i,rfl⟩ := loaded a
  obtain ⟨j,rfl⟩ := loaded b
  exact Integer.compare (borrowed:=true) body (.octet i) (.octet j)

end Keys.Octet

end ViveProofs.Libraries.IndexedSort
