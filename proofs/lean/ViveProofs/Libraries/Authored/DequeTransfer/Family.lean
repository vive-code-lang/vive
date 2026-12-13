-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Deque
import ViveProofs.Libraries.Authored.Certificate

/-! Appending a successfully split suffix restores the original
    word deque and leaves the fresh suffix allocation empty. -/
namespace ViveProofs.Libraries.Authored.DequeTransfer
open Vive.Core Reference.Library.WordDeque

variable (lib : Inventory files)
structure Family where
  append : Worker lib "deque_append" [.word] Catalog.Deque.append
  split : Worker lib "deque_split_off" [.word] Catalog.Deque.splitOff
def certify : Result (Family lib) := do
  return ⟨←Worker.read lib _ _ _,←Worker.read lib _ _ _⟩

variable {lib} (r : Request) (cut : Split.fits r) (allocated : (Split.init r).result=some d)
def rejoin : Append :=
  let t := Split.move r cut allocated
  ⟨⟨Split.before r,t.remaining,0,0,r.policy,(Split.init r).final⟩,Split.suffix r d,
    by rw [←Split.joined r cut allocated];exact t.complete⟩

local notation "a" => rejoin r cut allocated
private theorem enough : (a).space=Reserve.stay (a).need true := by
  unfold Append.space Reserve.result
  have room : Reserve.need (a).need ≤ (a).need.deq.cap := by
    unfold Reserve.need Append.need
    change (a).deq.len+(a).donor.len.toUInt64.toNat ≤ r.deq.cap
    rw [UInt64.toNat_ofNat_of_lt' (a).original.length]
    change (r.deq.items.take (Split.cut r)).length + (r.deq.items.drop (Split.cut r)).length ≤ r.deq.cap
    rw [←List.length_append,List.take_append_drop];exact r.valid.bound
  rw [if_pos room]

theorem Family.restore (f : Family lib) :
    f.split.runs (Split.spec r) ∧ f.append.runs (a).spec ∧
      (a).spec.ok ∧ (a).spec.out=#[some r.deq.owner,some d.owner] ∧ (a).spec.final=(Split.init r).final := by
  have space := enough r cut allocated
  have ok : (a).space.ok := by rw [space];rfl
  have original : (a).combined=r.deq := by
    rw [Append.combined,space]
    change {r.deq with items:=r.deq.items.take (Split.cut r)++r.deq.items.drop (Split.cut r)}=_
    rw [List.take_append_drop]
  have empty : (a).empty=d := by
    change {d with items:=[]}=d
    have nil_ : d.items=[] := congrArg Ring.items (Init.Request.success allocated).1
    rw [←nil_]
  refine ⟨f.split.executes r,f.append.executes a,ok,?_,?_⟩
  · change (a).output=_; rw [Append.output,if_pos ok,original,empty]
  · change (a).space.mem=_; rw [space];rfl
end ViveProofs.Libraries.Authored.DequeTransfer
