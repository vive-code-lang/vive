-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Laws
import Vive.Core.Reference.Library.Collection.Linked.Slot
import ViveProofs.Libraries.Slices.Keys

/-! Match the shared list traversal and its generated key equality
    worker against the checked specialization. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Membership
open Reference Reference.Library Collection.Linked IndexedSort
open StructuralKeys (Plan)
def code (equal : String) : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[2]⟩)) 1 1,
   .step (.borrow 4 0 ⟨true,[0]⟩) 2 2,.step (.borrow 5 0 ⟨true,[1]⟩) 3 3,
   .step (.cmp .eq (.reg 3) (.lit 0)) 18 4,.step (.bin .sub 6 (.reg 3) (.lit 1)) 5 5,
   .step (.borrowCell 7 4 (.reg 6)) 6 19,.step (.set 8 (.lit 1)) 7 7,
   .step (.call equal [] [7,1,8] []) 20 20,
   .step (.cmp .eq (.reg 8) (.lit 1)) 21 11,.step (.scalar 2 (.boolSet true)) 10 10,.ret true,
   .step (.bin .mul 9 (.reg 6) (.lit 2)) 12 12,.step (.bin .add 10 (.reg 9) (.lit 1)) 13 13,
   .step (.load 3 5 (.reg 10)) 14 22,.jump 3,.step (.scalar 2 (.boolSet false)) 16 16,.ret true,.ret false,
   .step (.endLoans [4,5]) 15 15,.step (.endLoans [4,5]) 17 17,
   .step (.endLoans [7]) 8 8,.step (.endLoans [4,5]) 9 9,.step (.endLoans [4,5]) 17 17]
abbrev Worker := Slices.Keyed .equality code 8
def inspect := Slices.Keyed.inspect .equality code 8 7
def args (a : Arena) (x : Value) (out : Option Value) := #[IndexedSort.ref a.pack,IndexedSort.ref x,out]
def items (key : Plan) (xs : List Node) (query : Value) := ∃ n∈xs, key.same n.item query
def shaped (key : Plan) (xs : List Node) := ∀ n∈xs,key.Ready n.item
theorem stream (h : shaped k xs) (r : k.Ready item) :
    items k xs item ↔ ∃ n∈xs,k.stream n.item=k.stream item := by
  constructor
  · rintro ⟨n,m,eq⟩; exact ⟨n,m,(StructuralKeys.Plan.stream_iff (h n m) r).mpr eq⟩
  · rintro ⟨n,m,eq⟩; exact ⟨n,m,(StructuralKeys.Plan.stream_iff (h n m) r).mp eq⟩
def source (a : Arena) := Value.indexed a.count a.rows
def link (a : Arena) := Value.owner a.id a.links
def state (a : Arena) (x : Value) (cur : UInt64) (s : Bank) : Bank
  | 0 => IndexedSort.ref a.pack | 1 => IndexedSort.ref x | 2 => none
  | 3 => Reference.Library.word cur
  | 4 => IndexedSort.ref (source a) | 5 => IndexedSort.ref (link a)
  | 7 => none | n => s n
theorem index {h : UInt64} (valid : h≠0) : (h-1).toNat=Collection.Linked.slot h := by
  have bound : (1:UInt64)≤h := by
    change 1≤h.toNat; have z : h.toNat≠0 := fun v => valid (UInt64.toNat_inj.mp v); omega
  rw [UInt64.toNat_sub_of_le _ _ bound]; rfl
theorem loan {a : Arena} {n : Node} (h : Collection.Linked.Resident a n)
    (table : liveAt slots 4=.ok (.reference (source a))) (idx : readArg slots (.reg 6)=.ok (n.id-1)) :
    runOp pol slots m (.borrowCell 7 4 (.reg 6))=.ok ⟨true,slots.set! 7 (IndexedSort.ref n.item),m⟩ := by
  simp only [runOp,idx,table,source,bind,Except.bind,pure,Except.pure,index (positive h),occupied h]
  rfl
end Membership

end ViveProofs.Libraries.Authored
