-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Neighbor
import Vive.Core.Reference.Library.Collection.Linked.Slot
import ViveProofs.Libraries.Slices.Keys

/-! Identify the actual link lookup and the generated comparator
    called by list membership. The comparator has a witness for
    the key declared in the source record table. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Membership
open Reference Reference.Library Collection.Linked IndexedSort
open StructuralKeys (Plan)
def fields : List Nat := [6,7,8,9,10,11]
def code (next compare : String) : List Instr :=
  [.step (.unpack 0 fields) 1 1,.step (.borrow 4 1 ⟨false,[]⟩) 2 2,
   .step (.set 12 (.reg 8)) 3 3,.step (.set 13 (.lit 1)) 4 4,.step (.set 14 (.lit 0)) 5 5,
   .step (.cmp .eq (.reg 12) (.lit 0)) 22 6,.step (.bin .sub 15 (.reg 12) (.lit 1)) 7 7,
   .step (.borrowCell 5 6 (.reg 15)) 8 24,.step (.set 3 (.lit 1)) 9 9,
   .step (.call compare [] [5,4,3] []) 10 10,.step (.drop 5) 11 11,
   .step (.cmp .eq (.reg 3) (.lit 1)) 26 12,.step (.call next [] [7,12,13,14] []) 13 28,
   .step (.set 12 (.reg 14)) 14 14,.jump 5,.step (.set 2 (.lit 1)) 16 16,.jump 18,
   .step (.set 2 (.lit 0)) 18 18,.step (.pack 0 fields) 19 19,.ret true,
   .step (.pack 0 fields) 21 21,.ret false,
   .step (.endLoans [4]) 23 23,.jump 17,.step (.endLoans [4]) 25 25,.jump 20,
   .step (.endLoans [4]) 27 27,.jump 15,.step (.endLoans [4]) 29 29,.jump 20]
structure Kernel (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) where
  link : IndexedSort.Target p
  reads : Neighbor.Certificate p link.proc
  cmp : Slices.Keyed .order (code link.name) 13 rs p q ty
def inspect (rs : List Record) (ty : Ty) (p : Checked) (q : CheckedProc) : Option (Kernel rs ty p q) := do
  let link ← IndexedSort.target p q 12
  let reads ← Neighbor.certify? p link.proc
  let cmp ← Slices.Keyed.inspect .order (code link.name) 13 9 rs p q ty
  return ⟨link,reads,cmp⟩
def args (a : Arena) (x : Value) (out : Option Value) := #[some a.pack,some x,out]
def items (key : Plan) (xs : List Node) (query : Value) := ∃ n∈xs, key.same n.item query
def shaped (key : Plan) (xs : List Node) := ∀ n∈xs,key.Ready n.item
theorem stream (h : shaped k xs) (r : k.Ready item) :
    items k xs item ↔ ∃ n∈xs,k.stream n.item=k.stream item := by
  constructor
  · rintro ⟨n,m,eq⟩; exact ⟨n,m,(StructuralKeys.Plan.stream_iff (h n m) r).mpr eq⟩
  · rintro ⟨n,m,eq⟩; exact ⟨n,m,(StructuralKeys.Plan.stream_iff (h n m) r).mp eq⟩
def source (a : Arena) := Value.indexed a.count a.rows
def link (a : Arena) := Value.owner a.id a.links
def state (a : Arena) (x : Value) (cur prev : UInt64) (s : Bank) : Bank
  | 0 => none | 1 => some x | 2 => none
  | 4 => IndexedSort.ref x | 5 => none
  | 6 => some (source a) | 7 => some (link a)
  | 8 => Reference.Library.word a.front | 9 => Reference.Library.word a.back | 10 => Reference.Library.word a.top | 11 => Reference.Library.word a.vacant
  | 12 => Reference.Library.word cur | 13 => Reference.Library.word 1 | 14 => Reference.Library.word prev
  | n => s n
theorem index {h : UInt64} (valid : h≠0) : (h-1).toNat=Collection.Linked.slot h := by
  have bound : (1:UInt64)≤h := by
    change 1≤h.toNat; have z : h.toNat≠0 := fun v => valid (UInt64.toNat_inj.mp v); omega
  rw [UInt64.toNat_sub_of_le _ _ bound]; rfl
theorem loan {a : Arena} {n : Node} (h : Collection.Linked.Resident a n)
    (table : liveAt slots 6=.ok (source a)) (idx : readArg slots (.reg 15)=.ok (n.id-1)) :
    runOp pol slots m (.borrowCell 5 6 (.reg 15))=.ok ⟨true,slots.set! 5 (IndexedSort.ref n.item),m⟩ := by
  simp only [runOp,idx,table,source,bind,Except.bind,pure,Except.pure,index (positive h),occupied h]
  rfl
end Membership

end ViveProofs.Libraries.Authored
