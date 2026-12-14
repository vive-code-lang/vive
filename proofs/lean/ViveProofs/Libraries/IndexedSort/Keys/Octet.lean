-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Integer
import ViveProofs.Arithmetic.Typed

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)

namespace Keys.Octet

/-- A named word destination precedes its source temporary in the frame.
    An inline operand allocates the octet before its widened word. -/
private def octetSlot (named : Bool) := if named then 4 else 3
private def wordSlot (named : Bool) := if named then 3 else 4

def pairCode (op : Op) (named := false) : List Instr :=
  let src := octetSlot named
  let dst := wordSlot named
  let cvt i : ScalarInstr := .integer (Integer.convert IntDomain.octet.rep) (.reg i) (.lit 0)
  [.step (.scalar src (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar dst (cvt src)) 2 2,
   .step (.scalar (src+2) (.project 1 ⟨true,[]⟩)) 3 3,
   .step (.scalar (dst+2) (cvt (src+2))) 4 4,
   .step op 5 5,
   .ret true]

def code := pairCode (.bin .order 2 (.reg 3) (.reg 5)) true

theorem loaded (h : Loaded (.scalar .octet) x) : ∃ b, x = .octet b := by
  obtain ⟨bs,off,h⟩ := h
  rw [Objects.Scalar.read] at h
  let z := IntDomain.octet.rep.decode (Objects.Scalar.gather (Objects.Scalar.width .octet) bs off)
  change (guard (IntDomain.octet.contains z) : Option Unit).bind (fun _ => some (Value.octet (intWord z).toUInt8)) = _ at h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
  exact ⟨_,Option.some.inj eq.symm⟩

private theorem number (x : UInt8) : IntDomain.octet.rep.decode x.toUInt64 = (x.toUInt64.toNat : Int) := by
  have small := x.toNat_lt
  simp [IntDomain.octet,IntDomain.full,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits]
  omega

theorem bits (x : UInt8) : Integer.bits IntDomain.octet.rep (.octet x) = x.toUInt64 := by
  change intWord (IntDomain.octet.rep.decode x.toUInt64) = x.toUInt64
  rw [number]
  exact (Arithmetic.count_word _).2

theorem le (x y : UInt8) : x.toUInt64 ≤ y.toUInt64 ↔ (integerOrder IntDomain.octet.rep).le (.octet x) (.octet y) := by
  change _ ↔ IntDomain.octet.rep.decode x.toUInt64 ≤ IntDomain.octet.rep.decode y.toUInt64
  rw [number,number,UInt64.le_iff_toNat_le]
  omega

def widened (x y : UInt8) (named : Bool) : Bank :=
  let src := octetSlot named
  let dst := wordSlot named
  let left := ((Words.bank (.octet x) (.octet y) 1).set src (some (.octet x))).put dst x.toUInt64
  (left.set (src+2) (some (.octet y))).put (dst+2) y.toUInt64

theorem readPair (body : Body q (pairCode op named) 4) (x y : UInt8)
    (next : At p pol q 7 4 m (widened x y named) P) :
    Produces p pol (Machine.frame q (pair (.octet x) (.octet y) 1)) m P := by
  let b := Words.bank (.octet x) (.octet y) 1
  let left := b.set (octetSlot named) (some (.octet x))
  let right := (left.put (wordSlot named) x.toUInt64).set (octetSlot named+2) (some (.octet y))
  refine Produces.start body (n := 7) (s := b) ?_ rfl
  cases named <;>
    refine At.advance (body.site 0) (ok := true) (t := left) (after := m) rfl ?_
  all_goals
    refine Integer.readBits (body.site 1) _ (.octet x) rfl rfl ?_
    rw [bits]
    refine At.advance (body.site 2) (ok := true) (t := right) (after := m) rfl ?_
    refine Integer.readBits (body.site 3) _ (.octet y) rfl rfl ?_
    rwa [bits]

theorem widen (body : Body q code 4) (x y : UInt8) :
    let rank := Words.rank x.toUInt64 y.toUInt64
    Produces p pol (Machine.frame q (pair (.octet x) (.octet y) 1)) m
      (fun ok out t => ok = true ∧ out = pair (.octet x) (.octet y) rank ∧ t = m) := by
  let rank := Words.rank x.toUInt64 y.toUInt64
  refine readPair body x y ?_
  refine At.write (body.site 4) 2 rank rfl ?_
  exact At.finish (body.site 5) (pair (.octet x) (.octet y) rank) rfl ⟨rfl,rfl,rfl⟩

theorem means (body : Body q code 4) :
    Means p q (.scalar .octet) (integerOrder IntDomain.octet.rep) := by
  intro pol m x y a b
  obtain ⟨i,rfl⟩ := loaded a
  obtain ⟨j,rfl⟩ := loaded b
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := widen (p := p) (pol := pol) (m := m) body i j
  exact ⟨fuel,_,ran,Rank.integerKeys _ _ (le i j) (le j i)⟩

end Keys.Octet

end ViveProofs.Libraries.IndexedSort
