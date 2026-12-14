-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Install.Vector
import ViveProofs.Libraries.Resident.KeySort.Planning.Worker

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Sorting

open Stable (Indices)
open Stable.Scratch (retire)
open Planning (enabled Reservation)

abbrev InOrder (v : Rows) := Sorted v.order v.values v.n

inductive Outcome (v : Rows) (pol : RunPolicy) (m : Memory) : Bool → Storage → Memory → Prop where
  | ready (ordered : InOrder v) : Outcome v pol m true v.data m
  | sorted (inversion : ¬InOrder v) (plan : Reservation pol m v.n (some a) mem)
      (moved : Reordered v ys) : Outcome v pol m true ys (retire a mem)
  | denied (inversion : ¬InOrder v) (plan : Reservation pol m v.n none mem) : Outcome v pol m false v.data mem

namespace Outcome

theorem accepted (h : Outcome v pol m ok ys after) : ok = true ↔ InOrder v ∨ enabled pol m v.n := by
  cases h with
  | ready a => exact ⟨fun _ => .inl a,fun _ => rfl⟩
  | sorted _ p _ => exact ⟨fun _ => .inr (p.accepted.mp rfl),fun _ => rfl⟩
  | denied r p =>
    have no : ¬enabled pol m v.n := fun e => Bool.noConfusion (p.accepted.mpr e)
    simp [r,no]

theorem reordered (h : Outcome v pol m true ys after) : Reordered v ys := by
  cases h with
  | ready h => exact .same h
  | sorted _ _ r => exact r

theorem untouched (h : Outcome v pol m false ys after) : ys = v.data := by
  cases h; rfl

theorem already (h : Outcome v pol m ok ys after) (ready : InOrder v) : ok = true ∧ ys = v.data ∧ after = m := by
  cases h with
  | ready => exact ⟨rfl,rfl,rfl⟩
  | sorted no _ _ | denied no _ => exact (no ready).elim

theorem capacity (h : Outcome v pol m ok ys after) : after.held = m.held := by
  cases h with
  | ready => rfl
  | sorted _ p _ => simp [retire,p.capacity,p.size]
  | denied _ p => simpa using p.capacity

end Outcome

def code (cmp plan permute : String) : List Instr :=
  [.step (.len 1 0) 1 1,
   .step (.set 2 (.lit 1)) 2 2,
   .step (.set 3 (.lit 1)) 3 3,
   .step (.cmp .lt (.reg 2) (.reg 1)) 4 14,
   .step (.bin .sub 4 (.reg 2) (.lit 1)) 5 5,
   .step (.call cmp [] [0,4,2,3] []) 6 16,
   .step (.cmp .eq (.reg 3) (.lit 2)) 7 12,
   .step (.call plan [] [0,6] []) 8 16,
   .step (.move 6 5) 9 9,
   .step (.call permute [] [0,5,1] []) 10 15,
   .step (.drop 5) 11 11,
   .ret true,
   .step (.bin .add 2 (.reg 2) (.lit 1)) 13 13,
   .jump 3,
   .ret true,
   .step (.drop 5) 16 16,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  cmp : Target p
  plan : Target p
  permute : Target p
  body : Body q (code cmp.name plan.name permute.name) 6
  comparison : Compare.Layout p cmp.proc projection
  planning : Planning.Layout p plan.proc projection
  install : Install.Certificate permute.proc

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  let cmp ← target p q 5
  let plan ← target p q 7
  let perm ← target p q 9
  return ⟨cmp,plan,perm,(← body? q (code cmp.name plan.name perm.name) 6).down,
    ← Compare.inspect p cmp.proc projection,← Planning.inspect p plan.proc projection,(← body? perm.proc Install.code 3).down⟩

def args (v : Rows) (ys : Storage) : Slots := #[some (.buffer v.cap ys)]
def base (v : Rows) (s : Bank) := (((s.set 0 v.slot).set 1 (reg v.n)).set 5 none).set 6 none
def state (v : Rows) (k : Nat) (s : Bank) := (base v s).set 2 (reg k)

def result (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok xs after =>
  ∃ ys, xs = args v ys ∧ Outcome v pol m ok ys after

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (k : Nat) (s : Bank) :=
  At p pol q 7 k m s (result v pol m)

end Sorting

end ViveProofs.Libraries.Resident.KeySort
