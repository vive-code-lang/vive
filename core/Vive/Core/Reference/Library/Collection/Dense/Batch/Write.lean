-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WriteRange
import Vive.Core.Reference.Library.Collection.Dense.Batch.Window

/-! Match the overflow guard and both routes of the installed
    write. The in-place arm retains every cell outside the window. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine

private def code (prepare : ProcInstance) : List Instr :=
  WriteRange.code 11
    [.step (callOp prepare [0,1,3]) 7 11,.step (.appendSlice 0 2) 8 11,
     .jump 10,.step (.copyFromSlice 0 (.reg 1) (.reg 5) 2) 10 11,.ret true,.ret false]

structure Writes (p : Checked) (q : CheckedProc) where
  prepare : Worker p (Prepare.Prepares p)
  body : Body q (code prepare.target) 4

private def range (w : Window) : WriteRange :=
  ⟨w.dst.cap,w.dst.items,w.first,Store.slice w.dst.data,w.dst.n,w.dst.items.size,
    rfl,rfl,w.dst.fits,Nat.lt_of_le_of_lt w.dst.valid w.dst.fit⟩

private def work (w : Window) (xs : Array Value) : Slots :=
  (range w).bodySlots xs []

private theorem Writes.inPlace (h : Writes p q) (w : Window) (within : w.stop ≤ w.dst.items.size) :
    Returns p w.dst.policy 2 ⟨q,9,work w w.dst.items⟩ w.dst.mem w.spec.ok w.spec.out w.spec.final := by
  have ok : w.ok := by
    apply decide_eq_true
    have := w.dst.valid
    unfold Window.stop at *
    omega
  have fit := Nat.lt_of_le_of_lt within (Nat.lt_of_le_of_lt w.dst.valid w.dst.fit)
  have stop : w.stop.toUInt64.toNat = w.stop := UInt64.toNat_ofNat_of_lt' fit
  let s := work w w.dst.items
  have copy := w.dst.overwrite
    (show liveAt s 2 = .ok (Store.slice w.dst.data) from rfl)
    (show liveAt s 0 = .ok (.buffer w.dst.cap w.dst.items) from rfl)
    (show readArg s (.reg 1) = .ok w.first from rfl)
    (show readArg s (.reg 5) = .ok w.stop.toUInt64 from rfl)
    stop (Nat.le_trans (Nat.le_of_eq stop) within)
  rw [stop] at copy
  simp only [Window.spec,Window.trim,ok,Nat.not_lt_of_ge within,decide_false,Bool.and_false,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨_,(step (h.body.site 9) copy).trans (ret (h.body.site 10)),rfl⟩

private theorem Writes.append (h : Writes p q) (w : Window) (big : w.dst.items.size < w.stop) (ok : w.ok) :
    Returns p w.dst.policy 3 ⟨q,7,work w w.prepare.prefix_⟩ w.prepare.after true
      (w.args w.result) w.prepare.after := by
  let s := work w w.prepare.prefix_
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  have room : w.prepare.prefix_.size + w.dst.n ≤ w.dst.cap := by
    simp only [Window.prepare,Prepare.Request.prefix_,Compaction.Truncate.kept,List.size_toArray,
      List.length_take,Array.length_toList]
    change min w.start _ + _ ≤ _
    rw [Nat.min_eq_left lo]
    exact hi
  have put := w.dst.append (m:=w.prepare.after)
    (show liveAt s 2 = .ok (Store.slice w.dst.data) from rfl)
    (show liveAt s 0 = .ok (.buffer w.dst.cap w.prepare.prefix_) from rfl) room
  rw [w.beyond big]
  exact ⟨_,(step (h.body.site 7) put).trans ((jump (h.body.site 8)).trans (ret (h.body.site 10))),rfl⟩

private theorem Writes.extended (h : Writes p q) (w : Window) (fit : w.stop < 2^64)
    (big : w.dst.items.size < w.stop) :
    Returns p w.dst.policy (10+3*w.spec.units+4) ⟨q,6,work w w.dst.items⟩ w.dst.mem
      w.spec.ok w.spec.out w.spec.final := by
  let s := work w w.dst.items
  have pass : ([0,1,3].map fun i => s[i]!).toArray = w.prepare.spec.args := rfl
  have begin_ := h.prepare.cert.executes w.prepare
  cases ok : w.ok <;>
    simp only [Adapter.Call.runs,Window.spec,Window.trim,Prepare.Request.spec,Prepare.Request.units,
      w.prepared fit,big,ok,decide_true,Bool.and_true,Bool.false_eq_true,↓reduceIte] at begin_ pass ⊢
  · have tail : Returns p w.dst.policy 3 ⟨q,11,s⟩ w.dst.mem false (w.args w.dst.items) w.dst.mem :=
      ⟨_,ret (h.body.site 11),rfl⟩
    have done := h.prepare.call (h.body.site 6) pass begin_ (by change 3≤3;decide) rfl tail
    exact done
  · have done := h.prepare.call (h.body.site 6) pass begin_ (by change 3≤3;decide) rfl (h.append w big ok)
    exact done

theorem Writes.executes (h : Writes p q) (w : Window) : w.spec.runs p q (20+3*w.spec.units) := by
  refine WriteRange.complete (range w) 0 h.body (h.body.site 11) (h.extended w) (h.inPlace w) (by omega) ?_
  intro overflow
  change ¬w.stop < 2^64 at overflow
  have bad : w.ok = false := by
    have := w.dst.fit
    simp [Window.ok,show ¬w.stop ≤ w.dst.cap by omega]
  simp [Window.spec,Window.trim,bad,range,WriteRange.args,Window.args]

def write? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Window.spec p q) := do
  let w ← Worker.find? p q 6 (Prepare.read? p)
  let b ← body? q (code w.target) 4
  let h : Writes p q := ⟨w,b.down⟩
  return ⟨⟨20,3⟩,h.executes⟩
end Vive.Core.Reference.Library.Collection.Dense.Batch
