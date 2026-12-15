-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Remove.Model

namespace ViveProofs.Libraries.BTree.Remove.Pair

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)

def code (erase shrink take : String) : List Instr :=
  [.step (.unpack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 1 1,
   .step (.borrow 12 4 ⟨false,[]⟩) 2 2,
   .step (.call erase [] [3, 12, 1, 6, 8, 11] []) 11 12,
   .step (.call shrink [] [3, 6, 8] []) 4 9,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 5 5,
   .ret false,
   .step (.call take [] [3, 5, 4, 6, 8, 10, 11, 2] []) 7 9,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 8 8,
   .ret true,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 10 10,
   .ret false,
   .step (.endLoans [12]) 6 6,
   .step (.endLoans [12]) 3 3]

structure Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  erase : Target p
  shrink : Target p
  take : Target p
  body : Body q (code erase.name shrink.name take.name) 10
  run_ : Delete.Layout p erase.proc k
  root : Shrink.Layout shrink.proc
  slot : TakeSlot.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Layout p q k) := do
  let a ← target p q 2
  let b ← target p q 3
  let c ← target p q 6
  let body ← body? q (code a.name b.name c.name) 10
  Layout.mk a b c body.down <$> Delete.inspect p a.proc k <*> Shrink.inspect b.proc <*> TakeSlot.inspect p c.proc

def state {v : Arena} (x : Entry.Needle v) (u : Indices) (head : Nat) (slot : Option Nat) :=
  (TakeSlot.current v (ref x.needle) u head 11 0 Bank.empty).set 11 (slot.bind reg)

variable {v : Arena} {x : Entry.Needle v} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem start {slot : Option Nat} (g : Layout p q v.projection)
    (ran : Returns p pol cost (Machine.frame g.erase.proc (Delete.args x)) m slot.isSome
      (Delete.fields x u v.root head slot) m)
    (done : At p pol q 13 (if slot.isSome then 6 else 3) m (state x u head slot) P) :
    Produces p pol (Machine.frame q (fields .pair v x.needle none)) m P := by
  let init := (Bank.empty.set 0 (some v.object)).set 1 (ref x.needle)
  refine Produces.start g.body (n:=13) (s:=init) ?_ rfl
  refine Records.unpack (g.body.site 0) (TakeSlot.parts v) rfl ?_
  refine At.borrow (g.body.site 1) v.entries rfl ?_
  let edit (s : Bank) := ((s.set 3 u.slot).set 8 (reg head)).set 11 (slot.bind reg)
  refine At.call g.erase (g.body.site 2) edit ran ?_ (restore_three rfl) ?_
  · have eq : reg v.freeNode.toNat=word v.freeNode := by
      unfold reg
      rw [show v.freeNode.toNat.toUInt64=v.freeNode from UInt64.ofNat_toNat]
    unfold Delete.args Delete.fields
    rw [eq];rfl
  cases slot <;> refine At.clear (g.body.site _) 12 rfl ?_ <;> exact done

end ViveProofs.Libraries.BTree.Remove.Pair
