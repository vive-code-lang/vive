-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Scalar
import ViveProofs.Arithmetic.Representation
import Vive.Core.Reference.Library.WordVector.Comparison
import ViveProofs.Libraries.IndexedSort.Comparator

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)

namespace Words

def value : Value → Nat
  | .word w => w.toNat
  | _ => 0

def order : Order Value := ⟨fun x y => value x ≤ value y,fun _ => Nat.le_refl _,Nat.le_trans⟩

theorem unpack (x : UInt64) : ObjectCodec.decode .word x = some (.word x) := by
  have fits := x.toNat_lt
  have dec : IntDomain.word.rep.decode x = x.toNat := by
    simp [IntDomain.word,IntDomain.full,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits]
    omega
  have range : IntDomain.word.contains (x.toNat : Int) := by
    simp [IntDomain.word,IntDomain.full,IntDomain.contains,IntRep.lower,IntRep.upper,IntRep.bits,IR.WordWidth.bits]
    omega
  have result : intWord x.toNat = x := by
    apply UInt64.toNat_inj.mp
    rw [Arithmetic.encode_nat]
    omega
  simp [ObjectCodec.decode,Ty.intDomain?,dec,range,result,guard,integerValue,show IntDomain.word ≠ IntDomain.octet by decide]

theorem read (bs : ByteArray) (x : Nat) :
    readObject (.scalar .word) bs x = some (.word (ObjectCodec.gather bs x 8)) := by
  rw [ObjectCodec.read_scalar,unpack,ObjectShape.layout.eq_def]
  rfl

theorem loaded (h : Loaded (.scalar .word) x) : ∃ a, x = .word a := by
  obtain ⟨bs,at_,h⟩ := h
  rw [read] at h
  exact ⟨_,Option.some.inj h.symm⟩

theorem sound (x y : UInt64) : Three order (.word x) (.word y) (rank x y) :=
  Rank.three (Rank.integerKeys x y UInt64.le_iff_toNat_le UInt64.le_iff_toNat_le)

abbrev code := WordVector.Comparison.order.code

def bank (x y : Value) (initial : UInt64) : Bank := ((Bank.empty.set 0 (ref x)).set 1 (ref y)).put 2 initial

theorem compare (body : Body q code 2) (x y initial : UInt64) :
    let result := pair (.word x) (.word y) (rank x y)
    ∃ fuel, Returns p pol fuel (Machine.frame q (pair (.word x) (.word y) initial)) m true result m := by
  exact ⟨4,WordVector.Comparison.order.compares body x y initial⟩

theorem comparator (body : Body q code 2) : Comparator p pol q (.scalar .word) order := by
  intro x y left right m
  obtain ⟨a,rfl⟩ := loaded left
  obtain ⟨b,rfl⟩ := loaded right
  obtain ⟨fuel,ran⟩ := compare (p := p) (pol := pol) (m := m) body a b 1
  exact ⟨fuel,_,ran,sound _ _⟩

end Words

end ViveProofs.Libraries.IndexedSort
