-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Access

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

namespace Words

def value : Value → Nat
  | .word w => w.toNat
  | _ => 0

def order : Order Value := ⟨fun x y => value x ≤ value y,fun _ => Nat.le_refl _,Nat.le_trans⟩

theorem unpack (x : UInt64) : Objects.Scalar.unpack .word x = some (.word x) := by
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
  simp [Objects.Scalar.unpack,Ty.intDomain?,dec,range,result,guard,integerValue,show IntDomain.word ≠ IntDomain.octet by decide]

theorem read (bs : ByteArray) (x : Nat) :
    readObject (.scalar .word) bs x = some (.word (Objects.Scalar.gather 8 bs x)) := by
  rw [Objects.Scalar.read,unpack]
  rfl

theorem loaded (h : Window.Loaded (.scalar .word) x) : ∃ a, x = .word a := by
  obtain ⟨bs,at_,h⟩ := h
  rw [read] at h
  exact ⟨_,Option.some.inj h.symm⟩

def rank (x y : UInt64) := IR.Bin.order.eval x y

theorem sound (x y : UInt64) : Three order (.word x) (.word y) (rank x y) := by
  unfold rank IR.Bin.eval
  by_cases lt : x < y
  · simp only [lt,↓reduceIte]
    exact ⟨.inl rfl,fun _ => Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt),by simp⟩
  · by_cases eq : x = y
    · subst y
      simp only [lt,beq_self_eq_true,↓reduceIte]
      exact ⟨.inr (.inl rfl),fun _ => order.refl _,fun _ => order.refl _⟩
    · have high : y.toNat ≤ x.toNat := Nat.le_of_not_gt (fun h => lt (UInt64.lt_iff_toNat_lt.mpr h))
      simp only [lt,beq_iff_eq,eq,↓reduceIte]
      exact ⟨.inr (.inr rfl),by simp,fun _ => high⟩

def code : List Instr :=
  [.step (.scalar 3 (.project 0 { indirect := true, fieldsRev := [] })) 1 1,
   .step (.scalar 4 (.project 1 { indirect := true, fieldsRev := [] })) 2 2,
   .step (.bin .order 2 (.reg 3) (.reg 4)) 3 3,
   .ret true]

def bank (x y : Value) (initial : UInt64) : Bank := ((Bank.empty.set 0 (ref x)).set 1 (ref y)).put 2 initial

theorem compare (body : Body q code 2) (x y initial : UInt64) :
    let result := pair (.word x) (.word y) (rank x y)
    ∃ fuel, Returns p pol fuel (Machine.frame q (pair (.word x) (.word y) initial)) m true result m := by
  let out := pair (.word x) (.word y) (rank x y)
  suffices h : Produces p pol (Machine.frame q (pair (.word x) (.word y) initial)) m
      (fun ok fields t => ok = true ∧ fields = out ∧ t = m) by
    obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := h
    exact ⟨fuel,ran⟩
  refine Produces.start body (s := bank (.word x) (.word y) initial) (n := 5) ?_ rfl
  refine At.write (body.site 0) 3 x rfl ?_
  refine At.write (body.site 1) 4 y rfl ?_
  refine At.write (body.site 2) 2 (rank x y) rfl ?_
  exact At.finish (body.site 3) out rfl ⟨rfl,rfl,rfl⟩

theorem comparator (body : Body q code 2) : Comparator p pol q (.scalar .word) order := by
  intro x y left right m
  obtain ⟨a,rfl⟩ := loaded left
  obtain ⟨b,rfl⟩ := loaded right
  obtain ⟨fuel,ran⟩ := compare (p := p) (pol := pol) (m := m) body a b 1
  exact ⟨fuel,_,ran,sound _ _⟩

end Words

end ViveProofs.Libraries.IndexedSort
