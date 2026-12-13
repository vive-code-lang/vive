-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Batch.Window

/-! Match the overflow guard and both routes of the installed
    write. The in-place arm retains every cell outside the window. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine

private def code (prepare : String) : List Instr :=
  [.step (.len 4 2) 1 1,.step (.bin .add 5 (.reg 1) (.reg 4)) 2 2,
   .step (.cmp .le (.reg 1) (.reg 5)) 3 11,.step (.set 3 (.reg 5)) 4 4,
   .step (.len 6 0) 5 5,.step (.cmp .lt (.reg 6) (.reg 5)) 6 9,
   .step (.call prepare [] [0,1,3] []) 7 11,.step (.appendSlice 0 2) 8 11,
   .jump 10,.step (.copyFromSlice 0 (.reg 1) (.reg 5) 2) 10 11,.ret true,.ret false]

structure Writes (p : Checked) (q : CheckedProc) where
  prepare : Worker p (Prepare.Prepares p)
  body : Body q (code prepare.name) 4

private def measured (w : Window) : Slots :=
  ((((w.args w.dst.items).push none).push (word w.dst.n.toUInt64)).push (word w.stop.toUInt64)).push none
private def work (w : Window) (xs : Array Value) : Slots :=
  ((((w.args xs).push (word w.stop.toUInt64)).push (word w.dst.n.toUInt64)).push
    (word w.stop.toUInt64)).push (word w.dst.items.size.toUInt64)

private theorem Writes.start (h : Writes p q) (w : Window) :
    run p w.dst.policy q w.dst.mem (fuel+3) 0 (entrySlots q (w.args w.dst.items)) =
      run p w.dst.policy q w.dst.mem fuel (if w.stop < 2^64 then 3 else 11) (measured w) := by
  let first := (w.args w.dst.items) ++ #[none,none,none,none]
  let len := first.set! 4 (word w.dst.n.toUInt64)
  have n : runOp w.dst.policy first w.dst.mem (.len 4 2) = .ok ⟨true,len,w.dst.mem⟩ := rfl
  have add : runOp w.dst.policy len w.dst.mem (.bin .add 5 (.reg 1) (.reg 4)) =
      .ok ⟨true,measured w,w.dst.mem⟩ := by
    have value : w.stop.toUInt64 = w.first + w.dst.n.toUInt64 := by
      simp [Window.stop,Window.start]
    rw [measured,value];rfl
  have test : runOp w.dst.policy (measured w) w.dst.mem (.cmp .le (.reg 1) (.reg 5)) =
      .ok ⟨decide (w.stop < 2^64),measured w,w.dst.mem⟩ := by
    have fit : IR.Cmp.le.eval w.first w.stop.toUInt64 = decide (w.stop < 2^64) := by
      simpa only [Window.stop,Window.start,show w.first.toNat.toUInt64=w.first from UInt64.ofNat_toNat]
        using addition_fits w.first.toNat_lt w.dst.fits
    rw [←fit];rfl
  rw [entry_vacant_locals h.body.vacant]
  change run _ _ _ _ _ _ first = _
  rw [step (h.body.site 0) n,if_pos rfl,step (h.body.site 1) add,if_pos rfl,step (h.body.site 2) test]
  simp

private theorem Writes.select (h : Writes p q) (w : Window) (fit : w.stop < 2^64) :
    run p w.dst.policy q w.dst.mem (fuel+3) 3 (measured w) =
      run p w.dst.policy q w.dst.mem fuel (if w.dst.items.size < w.stop then 6 else 9) (work w w.dst.items) := by
  let set_ := (measured w).set! 3 (word w.stop.toUInt64)
  let s := work w w.dst.items
  have stop : runOp w.dst.policy (measured w) w.dst.mem (.set 3 (.reg 5)) = .ok ⟨true,set_,w.dst.mem⟩ := rfl
  have old : runOp w.dst.policy set_ w.dst.mem (.len 6 0) = .ok ⟨true,s,w.dst.mem⟩ := rfl
  have test : runOp w.dst.policy s w.dst.mem (.cmp .lt (.reg 6) (.reg 5)) =
      .ok ⟨decide (w.dst.items.size < w.stop),s,w.dst.mem⟩ := by
    rw [←cmp_lt (Nat.lt_of_le_of_lt w.dst.valid w.dst.fit) fit];rfl
  rw [step (h.body.site 3) stop,if_pos rfl,step (h.body.site 4) old,if_pos rfl,step (h.body.site 5) test]
  simp [s]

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
  have site : q.code[6]? = some (.step (.call h.prepare.name [] [0,1,3] []) 7 11) := h.body.site 6
  have pass : ([0,1,3].map fun i => s[i]!).toArray = w.prepare.spec.args := rfl
  have begin_ := h.prepare.cert.executes w.prepare
  cases ok : w.ok <;>
    simp only [Adapter.Call.runs,Window.spec,Window.trim,Prepare.Request.spec,Prepare.Request.units,
      w.prepared fit,big,ok,decide_true,Bool.and_true,Bool.false_eq_true,↓reduceIte] at begin_ pass ⊢
  · have tail : Returns p w.dst.policy 3 ⟨q,11,s⟩ w.dst.mem false (w.args w.dst.items) w.dst.mem :=
      ⟨_,ret (h.body.site 11),rfl⟩
    have done := h.prepare.call site pass begin_ (by change 3≤3;decide) (by rw [Range.restore_moved];rfl) tail
    exact done
  · have done := h.prepare.call site pass begin_ (by change 3≤3;decide) (by rw [Range.restore_moved];rfl) (h.append w big ok)
    exact done

theorem Writes.executes (h : Writes p q) (w : Window) : w.spec.runs p q (20+3*w.spec.units) := by
  by_cases fit : w.stop < 2^64
  · have before_ (fuel : Nat) := h.start w (fuel:=fuel+3)
    simp only [fit,↓reduceIte] at before_
    by_cases big : w.dst.items.size < w.stop
    · have next := h.select w fit (fuel:=10+3*w.spec.units+4)
      rw [if_pos big] at next
      exact ((h.extended w fit big).before ((before_ _).trans next)).extend (by omega)
    · have next := h.select w fit (fuel:=2)
      rw [if_neg big] at next
      exact ((h.inPlace w (Nat.le_of_not_gt big)).before ((before_ _).trans next)).extend (by omega)
  · have bad : w.ok=false := by
      unfold Window.ok
      have := w.dst.fit
      simp [show ¬w.stop≤w.dst.cap by omega]
    have before_ := h.start w (fuel:=1)
    rw [if_neg fit] at before_
    have tail : Returns p w.dst.policy 1 ⟨q,11,measured w⟩ w.dst.mem false (w.args w.dst.items) w.dst.mem :=
      ⟨_,ret (h.body.site 11),rfl⟩
    simp only [Window.spec,Window.trim,bad,Bool.false_and,Bool.false_eq_true,↓reduceIte,Adapter.Call.runs]
    exact (tail.before before_).extend (by omega)

def write? [DecidableEq Instr] (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation Window.spec p q) := do
  let w ← Worker.find? p q 6 (Prepare.read? p)
  let b ← body? q (code w.name) 4
  let h : Writes p q := ⟨w,b.down⟩
  return ⟨⟨20,3⟩,h.executes⟩
end Vive.Core.Reference.Library.Collection.Dense.Batch
