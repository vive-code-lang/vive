-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Reader
import Vive.Core.Reference.Library.WordDeque.Rotate.Slots

/-! A long sparse turn passes both directional counts and the starting
    head. The interval worker returns the new head in a separate slot. -/
namespace Vive.Core.Reference.Library.WordDeque.Rotate.Long
open Adapter
variable {α : Type} [Resident α] {q d : Operation}
private abbrev Case (α : Type) [Resident α] (q d : Operation) := Input α q (.start (.sparse d true))

private theorem fit (x : Case α q d) (s : Operation) : amount q x.val s < 2^64 :=
  Nat.lt_of_le_of_lt (amount_le (holds x.property).1) x.val.valid.length

private def req (x : Case α q d) : Request α := {x.val with
  a := (amount q x.val .left).toUInt64
  b := (amount q x.val .right).toUInt64}

private def input (x : Case α q d) : Part.Input α .start :=
  let h := holds x.property
  let le : min (req x).a.toNat (req x).b.toNat ≤ (req x).deq.len := by
    apply Nat.le_trans (Nat.min_le_left ..)
    change (amount q x.val .left).toUInt64.toNat ≤ x.val.deq.len
    rw [UInt64.toNat_ofNat_of_lt' (fit x .left)]
    exact amount_le h.1
  ⟨Part.Run.start (req x) le h.2.2.1,rfl,rfl⟩

private theorem agrees (x : Case α q d) : (input x).val.result = q.result x.val := by
  have side := (holds x.property).2.2.2
  let l := amount q x.val .left
  let r := amount q x.val .right
  change d=.left ↔ l ≤ r at side
  change turn (if l.toUInt64.toNat ≤ r.toUInt64.toNat then .left else .right)
    x.val.deq (min l.toUInt64.toNat r.toUInt64.toNat) = _
  rw [Operation.result,x.property,UInt64.toNat_ofNat_of_lt' (fit x .left),
    UInt64.toNat_ofNat_of_lt' (fit x .right)]
  cases d
  · rw [if_pos (side.mp rfl),Nat.min_eq_left (side.mp rfl)]
  · have gt : ¬l ≤ r := by intro h;have e := side.mpr h;contradiction
    rw [if_neg gt,Nat.min_eq_right (by omega : r ≤ l)]

private def args (q : Operation) (done : Bool) : Frame :=
  #[atom done,reg .head,reg .len,reg .cap,reg (selected q .left),reg (selected q .right),
    if done then reg .rotated else .vacant]

private theorem rendered (x : Case α q d) (done : Bool) :
    let s := (input x).val
    (env q _ x).slots (args q done) = Part.args s
      (if done then s.result else s.deq).image.storage (if done then some s.result.head.toUInt64 else none) := by
  dsimp only
  rw [agrees]
  let e := env q _ x
  have l : e.scalar (selected q .left) = (req x).a := selected_val q .left _ x
  have r : e.scalar (selected q .right) = (req x).b := selected_val q .right _ x
  cases done <;> change #[_,_,_,_,word (e.scalar (selected q .left)),word (e.scalar (selected q .right)),_] = _ <;>
    rw [l,r] <;> rfl

private def summary (g : Part.Kernel α p proc) :
    Summary (env (α:=α) q (.start (.sparse d true))) p
      (entry (env (α:=α) q (.start (.sparse d true))) proc (args q false)) m :=
  ⟨true,args q true,m,⟨0,g.proof.rate⟩,false,fun x => by
    have ran := g.runs (input x)
    simp only [Cost.bound,Nat.zero_add,entry,rendered]
    exact ran,by intro no;contradiction⟩

def worker [DecidableEq Instr] (p : Checked) (q d : Operation) :
    Summarize (env (α:=α) q (.start (.sparse d true))) p := fun proc f _ => do
  if h : f = args q false then
    let g ← Part.inspect (α:=α) p proc
    return h ▸ summary g
  none

end Vive.Core.Reference.Library.WordDeque.Rotate.Long
