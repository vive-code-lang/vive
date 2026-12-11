-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Map
import Vive.C.Sync.Native.Step

/-! Interpret all symbolic words in the active, suspended and captured private frames. The map commutes with storing a frame, taking pointer actuals, restoring a result and selecting the parent’s continuation after a join. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Map)
namespace Bind
variable (f : Map W V X Y) {label : String}

def frame (r : Frame W V) : Frame X Y := ⟨r.fn,r.pc,f.slots r.cells⟩
def save (r : Saved W V) : Saved X Y := ⟨frame f r.frame,r.call⟩
def stack (r : Stack W V) := r.map (save f)
def cursor (s : Cursor W V) : Cursor X Y := ⟨frame f s.frame,stack f s.stack⟩
def question (s : Question W V) : Question X Y := ⟨save f s.saved,stack f s.stack,f.slots s.args⟩
def branch (s : Branch W V) : Branch X Y := ⟨cursor f s.parent,s.gate,cursor f s.left,cursor f s.right⟩
def head : Head W V → Head X Y
  | .ret r => .ret (f.result r)
  | .pending q => .pending (question f q)
  | .fork b => .fork (branch f b)
def move : Step W V → Step X Y
  | .cont c => .cont (cursor f c)
  | .yielded h => .yielded (head f h)

theorem write : (frame f r).write (f.store s) l = frame f (r.write s l) := by simp [Frame.write,frame,f.params]

theorem returned : (frame f r).ret tag = f.result (r.ret tag) := by
  simp [Frame.ret,frame,Map.result,f.initial,f.params]

theorem capture : (frame f r).capture args = (r.capture args).map f.slots := by
  simp only [Frame.capture,frame,f.initial,f.scope,f.capture]
  split <;> rfl

theorem restore : (frame f r).restore args (f.result out) label = (r.restore args out label).map (frame f) := by
  unfold Frame.restore
  rw [show (frame f r).cells = f.slots r.cells from rfl,f.initial,show (f.result out).slots = f.slots out.slots from rfl,
    f.restore]
  cases Callback.Workers.retain (Callback.Workers.init r.cells) (Callback.Workers.addresses args) out.slots
  · rfl
  · exact congrArg some (write f)

theorem start : Native.start w ms (f.slots args) = (Native.start w ms args).map (frame f) := by
  unfold Native.start
  simp only [f.size]
  split <;> simp [frame,f.initial,f.params]

theorem enter : Native.enter p sym ms (f.slots args) = (Native.enter p sym ms args).map (frame f) := by
  unfold Native.enter
  cases Callback.Workers.find p sym <;> first | rfl | exact start f

theorem boot : Native.boot p sym ms (f.slots args) = (Native.boot p sym ms args).map (cursor f) := by
  unfold Native.boot
  rw [enter]
  cases Native.enter p sym ms args <;> rfl

theorem back : Native.back (save f k) (stack f xs) (f.result out) = (Native.back k xs out).map (cursor f) := by
  simp only [Native.back,save,show (f.result out).status = out.status from rfl,restore]
  cases k.frame.restore k.call.args out (k.call.exit out.status) <;> rfl

theorem answer : (question f q).answer (f.result out) = (q.answer out).map (cursor f) := back f

theorem launch : Native.launch p (frame f r) a = (Native.launch p r a).map (cursor f) := by
  unfold Native.launch
  rw [capture]
  cases r.capture a.args
  · rfl
  · rename_i args
    simp only [Option.map,bind,Option.bind,enter]
    cases Native.enter p a.symbol (a.args.map Callback.Workers.Actual.mode) args <;> rfl

theorem decline : (branch f b).decline = cursor f b.decline := rfl

theorem join : (branch f b).join (f.result l) (f.result r) = (b.join l r).map (cursor f) := by
  unfold Branch.join
  simp only [branch,cursor,show (f.result l).status=l.status from rfl,show (f.result r).status=r.status from rfl,restore]
  let good := l.status != .fault && r.status != .fault
  let label := b.gate.next (l.status == .success) (r.status == .success)
  by_cases pass : good
  · change (l.status != .fault && r.status != .fault) = true at pass
    simp only [guard,pass,↓reduceIte]
    cases a : b.parent.frame.restore b.gate.left.args l label <;> simp only [label] at a
    · rfl
    · rename_i m
      simp only [Option.map,bind,Option.bind,pure,restore]
      cases m.restore b.gate.right.args r label <;> rfl
  · change ¬(l.status != .fault && r.status != .fault) = true at pass
    simp [guard,pass]
    rfl

end Bind

end Vive.C.Sync.Native
