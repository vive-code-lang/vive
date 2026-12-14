-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Element.Model

namespace Vive.Core.Reference.Library.PackedKey.Element
open Machine

private def code : List Instr :=
  [.step (.scalar 3 (.project 0 ⟨true,[1]⟩)) 1 1,
   .step (.cmp .lt (.reg 1) (.reg 3)) 2 12,
   .step (.bin .band 5 (.reg 1) (.lit 7)) 3 3,.step (.bin .sub 6 (.lit 7) (.reg 5)) 4 4,
   .step (.bin .mul 4 (.reg 6) (.lit 8)) 5 5,.step (.borrow 8 0 ⟨true,[0]⟩) 6 6,
   .step (.bin .shr 9 (.reg 1) (.lit 3)) 7 7,.step (.load 7 8 (.reg 9)) 8 13,
   .step (.drop 8) 9 9,.step (.bin .shr 10 (.reg 7) (.reg 4)) 10 10,
   .step (.bin .band 2 (.reg 10) (.lit 255)) 11 11,.ret true,.ret false,.step (.endLoans [8]) 12 12]

private def row (x : Input) (offset back shift loan slot data tmp out : Option Value := none) : Slots :=
  #[some (ContentKey.view x.k),word x.i,out,word x.k.size,shift,offset,back,data,loan,slot,tmp]
variable {p : Checked} {q : CheckedProc} (x : Input) (c : Body q code 8)
include c

private theorem reads (h : valid x) :
    Returns p x.policy 10 ⟨q,2,row x⟩ x.mem true (args x (word (value x))) x.mem := by
  let a := word (x.i &&& 7)
  let b := word (7-(x.i &&& 7))
  let s := (8*lane x).toUInt64
  let data := some x.k.data.view
  let j := word (index x).toUInt64
  let v := x.k.data.cells[index x]!
  let t := word (IR.Bin.shr.eval v s)
  let full (loan slot data tmp out : Option Value := none) := row x a b (word s) loan slot data tmp out
  let result := full none j (word v) t (word (value x))
  have mul : runOp x.policy (row x a b) x.mem (.bin .mul 4 (.reg 6) (.lit 8))=.ok ⟨true,full none,x.mem⟩ := by
    unfold full s;rw [←amount];rfl
  have group : runOp x.policy (full data) x.mem (.bin .shr 9 (.reg 1) (.lit 3))=.ok ⟨true,full data j,x.mem⟩ := by
    unfold j;rw [←position];rfl
  have get : runOp x.policy (full data j) x.mem (.load 7 8 (.reg 9))=.ok ⟨true,full data j (word v),x.mem⟩ := by
    have yes := fits h
    have one : x.k.data.cells[index x]?=some v := by unfold v;rw [getElem!_def,Array.getElem?_eq_getElem yes]
    rw [OwnerKey.loadCell (xs:=x.k.data.cells) rfl rfl (Nat.lt_trans yes x.k.data.fits),one];rfl
  have drop : runOp x.policy (full data j (word v)) x.mem (.drop 8)=.ok ⟨true,full none j (word v),x.mem⟩ := by
    change Except.ok (Effect.mk true (full none j (word v)) (release (.reference x.k.data.owner) x.mem))=_
    rw [release]
  have take : runOp x.policy (full none j (word v) t) x.mem (.bin .band 2 (.reg 10) (.lit 255))=
      .ok ⟨true,result,x.mem⟩ := by unfold result;rw [←extract];rfl
  refine ⟨result,?_,rfl⟩
  calc
    _ = run p x.policy q x.mem 9 3 (row x a) := step (ok:=true) (c.site 2) rfl
    _ = run p x.policy q x.mem 8 4 (row x a b) := step (ok:=true) (c.site 3) rfl
    _ = run p x.policy q x.mem 7 5 (full none) := step (c.site 4) mul
    _ = run p x.policy q x.mem 6 6 (full data) := step (ok:=true) (c.site 5) rfl
    _ = run p x.policy q x.mem 5 7 (full data j) := step (c.site 6) group
    _ = run p x.policy q x.mem 4 8 (full data j (word v)) := step (c.site 7) get
    _ = run p x.policy q x.mem 3 9 (full none j (word v)) := step (c.site 8) drop
    _ = run p x.policy q x.mem 2 10 (full none j (word v) t) := step (ok:=true) (c.site 9) rfl
    _ = run p x.policy q x.mem 1 11 result := step (c.site 10) take
    _ = _ := ret (c.site 11)

private theorem gets : (spec x).runs p q 12 := by
  let initial := (row x).set! 3 none
  have blank : args x none ++ Array.replicate 8 none=initial := rfl
  have size : runOp x.policy initial x.mem (.scalar 3 (.project 0 ⟨true,[1]⟩))=.ok ⟨true,row x,x.mem⟩ := rfl
  have cmp : IR.Cmp.lt.eval x.i x.k.size=decide (valid x) := by
    unfold valid
    simpa using cmp_lt x.i.toNat_lt x.k.size.toNat_lt
  have test : runOp x.policy (row x) x.mem (.cmp .lt (.reg 1) (.reg 3))=.ok ⟨decide (valid x),row x,x.mem⟩ := by
    rw [←cmp];rfl
  have next : Returns p x.policy 10 ⟨q,if decide (valid x) then 2 else 12,row x⟩ x.mem
      (decide (valid x)) (args x (if valid x then word (value x) else none)) x.mem := by
    by_cases h : valid x
    · rw [decide_eq_true h,if_pos h];exact reads x c h
    · rw [decide_eq_false h,if_neg h]
      have miss : Returns p x.policy 1 ⟨q,12,row x⟩ x.mem false (args x none) x.mem :=
        ⟨_,ret (c.site 12),rfl⟩
      exact miss.extend (by decide)
  unfold Adapter.Call.runs spec frame
  rw [entry_vacant_locals c.vacant,blank]
  exact next.before ((step (c.site 0) size).trans (step (c.site 1) test))

omit c in
def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let c ← body? q code 8
  return ⟨⟨12,0⟩,fun x => gets x c.down⟩

end Vive.Core.Reference.Library.PackedKey.Element
