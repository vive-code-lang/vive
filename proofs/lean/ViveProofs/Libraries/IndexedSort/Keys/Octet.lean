-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects (Window)

namespace Keys.Octet

def code (name : String) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[]⟩)) 1 1,
   .step (.scalar 4 (.project 1 ⟨true,[]⟩)) 2 2,
   .step (.scalar 5 (.wordOfOctet 3)) 3 3,
   .step (.scalar 6 (.wordOfOctet 4)) 4 4,
   .step (.call name [] [5,6,2] []) 5 6,
   .ret true,.ret false]

def widenedCode : List Instr := [.step (.bin .order 2 (.reg 0) (.reg 1)) 1 1,.ret true]

theorem loaded (h : Window.Loaded (.scalar .octet) x) : ∃ b, x = .octet b := by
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

private def widened (x y r : UInt64) : Slots := #[word x,word y,word r]

private theorem direct (body : Body q widenedCode 0) (x y : UInt64) :
    Returns p pol 2 (Machine.frame q (widened x y 1)) m true (widened x y (Words.rank x y)) m := by
  let out := widened x y (Words.rank x y)
  have op : runOp pol (widened x y 1) m (.bin .order 2 (.reg 0) (.reg 1)) = .ok ⟨true,out,m⟩ := rfl
  simp only [Machine.frame,entry_vacant_locals body.vacant]
  exact ⟨_,(Library.step (body.site 0) op).trans (Library.ret (body.site 1)),rfl⟩

private theorem widen (target_ : Target p) (callee : Body target_.proc widenedCode 0)
    (body : Body q (code target_.name) 4) (x y : UInt8) :
    let rank := Words.rank x.toUInt64 y.toUInt64
    Produces p pol (Machine.frame q (pair (.octet x) (.octet y) 1)) m
      (fun ok out t => ok = true ∧ out = pair (.octet x) (.octet y) rank ∧ t = m) := by
  let rank := Words.rank x.toUInt64 y.toUInt64
  let b := Words.bank (.octet x) (.octet y) 1
  refine Produces.start body (n := 7) (s := b) ?_ rfl
  refine At.advance (body.site 0) (ok := true) (t := b.set 3 (some (.octet x))) (after := m) rfl ?_
  refine At.advance (body.site 1) (ok := true) (t := (b.set 3 (some (.octet x))).set 4 (some (.octet y))) (after := m) rfl ?_
  refine At.write (body.site 2) 5 x.toUInt64 rfl ?_
  refine At.write (body.site 3) 6 y.toUInt64 rfl ?_
  refine At.call target_ (body.site 4) (·.put 2 rank) (direct callee x.toUInt64 y.toUInt64) rfl (by exact Nat.le_refl 3)
    (restore_set (by simp) rfl) ?_
  exact At.finish (body.site 5) (pair (.octet x) (.octet y) rank) rfl ⟨rfl,rfl,rfl⟩

theorem means (target_ : Target p) (callee : Body target_.proc widenedCode 0) (body : Body q (code target_.name) 4) :
    Means p q (.scalar .octet) (integerOrder IntDomain.octet.rep) := by
  intro pol m x y a b
  obtain ⟨i,rfl⟩ := loaded a
  obtain ⟨j,rfl⟩ := loaded b
  obtain ⟨fuel,_,_,_,ran,rfl,rfl,rfl⟩ := widen (pol := pol) (m := m) target_ callee body i j
  exact ⟨fuel,_,ran,Rank.integerKeys _ _ (le i j) (le j i)⟩

end Keys.Octet

end ViveProofs.Libraries.IndexedSort
