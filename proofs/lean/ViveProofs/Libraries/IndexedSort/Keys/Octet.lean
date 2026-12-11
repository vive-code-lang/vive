-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)

namespace Keys.Octet

/-- Each borrowed octet is widened once before comparing the two words. -/
def pairCode (op : Op) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.wordOfOctet 3)) 2 2,
   .step (.scalar 5 (.project 1 ⟨true,[]⟩)) 3 3,
   .step (.scalar 6 (.wordOfOctet 5)) 4 4,
   .step op 5 5,
   .ret true]

def code := pairCode (.bin .order 2 (.reg 4) (.reg 6))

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

theorem le (x y : UInt8) : x.toUInt64 ≤ y.toUInt64 ↔ (integerOrder IntDomain.octet.rep).le (.octet x) (.octet y) := by
  change _ ↔ IntDomain.octet.rep.decode x.toUInt64 ≤ IntDomain.octet.rep.decode y.toUInt64
  rw [number,number,UInt64.le_iff_toNat_le]
  omega

def widened (x y : UInt8) : Bank :=
  ((((Words.bank (.octet x) (.octet y) 1).set 3 (some (.octet x))).put 4 x.toUInt64).set 5 (some (.octet y))).put 6 y.toUInt64

theorem readPair (body : Body q (pairCode op) 4) (x y : UInt8) (next : At p pol q 7 4 m (widened x y) P) :
    Produces p pol (Machine.frame q (pair (.octet x) (.octet y) 1)) m P := by
  let b := Words.bank (.octet x) (.octet y) 1
  let left := b.set 3 (some (.octet x))
  refine Produces.start body (n := 7) (s := b) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := left) (after := m) rfl ?_
  refine At.write (body.site 1) 4 x.toUInt64 rfl ?_
  refine At.advance (body.site 2) (ok := true) (t := (left.put 4 x.toUInt64).set 5 (some (.octet y))) (after := m) rfl ?_
  exact At.write (body.site 3) 6 y.toUInt64 rfl next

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
