-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Copy.Result
import ViveProofs.Renderer.Views.Mapping.Commit

/-! Finalize the frame after the packed transfer. Its unobserved
    byte scratch and partial counters may differ from the scalar
    expansion. The public return, heap and parameter prefix agree. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open ByteCopy (Locals board publish)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable (c : Check find w p) (a : Inputs w s p j) (t : Locals)
variable {st : Payload} {m : Heap}

def last (c : Check find w p) := c.route.label (c.route.writeLane p p.target.bytes+2)

def ending (c : Check find w p) (s : Slots) (t : Locals) (m : Heap) : Frame :=
  ⟨last c,publish w s t,m⟩

include a in
theorem result_step : C.Views.step w ⟨p.exit,board w s t,m⟩ = .running (ending c s t m) := by
  have wr := integer (ByteCopy.writing c.places a.toInputs t)
  unfold ByteCopy.access Plan.base at wr
  have slot_ : putWord w.vars (board w s t) c.route.spec.result t.written = some (publish w s t) :=
    Paint.storeSlot c.places.result (by have := a.room; simp [board]; omega)
  simp [C.Views.step,c.finish.2.1,Block.eval,wr,slot_,ending,last]

private theorem ret_step (ok : w.fetch loc = some (.ret status)) : C.Views.step w ⟨loc,u,m⟩ = .returned status u m := by
  simp [C.Views.step,ok,Block.eval]

theorem exit_ (ok : w.fetch loc = some (.ret status)) :
    Passage find Packed.portable 1 (.go w ⟨loc,u,m⟩ ks) (leave status u m ks) := by
  refine .step (by intro _ h; rw [ok] at h; cases h) ?_
  simp [advance,ordinary,ok,ret_step ok]
  exact .done

include c a in
theorem suffix : Passage find Packed.portable 2 (point w s ks p.exit t m) (leave true (publish w s t) m ks) := by
  have step_ : advance find w ⟨p.exit,board w s t,m⟩ ks = .go w (ending c s t m) ks := by
    simp [advance,ordinary,c.finish.2.1,result_step c a]
  refine .step (by intro _ h; rw [c.finish.2.1] at h; cases h) ?_
  rw [step_]
  exact exit_ c.finish.2.2.1

def saved (base : Locals) (st : Payload) := st.last.elim base (receive base)
def counted (p : Plan) (j : Job) (t : Locals) := {t with read := j.count,written := j.written p}

include c a in
theorem keeping (valid : Shown p st) :
    p.binding.keep w.vars (board w s t) st.last = some (board w s (saved t st)) := by
  cases h : st.last
  · simp [Binding.keep,saved,h]
  · simpa [saved,h] using keep c a t (valid _ h)

include c a in
private theorem counts : p.counters j w.vars (board w s t) = some (board w s (counted p j t)) := by
  have rd := ByteCopy.writeRd c.places.read a.room t j.count
  have wr := ByteCopy.writeWr c.places.written a.room {t with read := j.count} (j.written p)
  unfold Plan.base at rd wr
  simp [Plan.counters,board,rd,wr,counted]

def Closed (w : Worker) (s : Slots) := board w s (ByteCopy.origin w.params.length s) = s

private def held (w : Worker) (s : Slots) (st : Payload) := saved (ByteCopy.origin w.params.length s) st

include c a in
theorem retain (start : Closed w s) (valid : Shown p st) :
    p.binding.keep w.vars s st.last = some (board w s (held w s st)) := by
  have h := keeping c a (ByteCopy.origin w.params.length s) valid
  rw [start] at h
  exact h

include c a in
private theorem positive (start : Closed w s) (valid : Shown p st) :
    p.complete j w s (true,st) = some (true,ending c s (counted p j (held w s st)) st.heap) := by
  have ret_ (u) : C.Views.step w (ending c s u st.heap) = .returned true (publish w s u) st.heap := ret_step c.finish.2.2.1
  simp only [Plan.complete,retain c a start valid,Option.bind_eq_bind,Option.some_bind,if_true,counts c a,
    result_step c a,ret_,Option.pure_def]
  rfl

def refused (p : Plan) (w : Worker) (s : Slots) (st : Payload) : Frame :=
  ⟨p.binding.site.no,board w s (held w s st),st.heap⟩

include c a in
private theorem negative (start : Closed w s) (valid : Shown p st) :
    p.complete j w s (false,st) = some (false,refused p w s st) := by
  simp [Plan.complete,retain c a start valid,ret_step c.finish.2.2.2,refused]

theorem equal : PrefixEq w.params.length (board w s t) (board w s t') := by
  constructor
  · simp [board]
  · intro i low
    simp [board,ByteCopy.before (by omega : i < w.params.length+3)]

inductive Published (w : Worker) (ks : List Saved) : Option (Bool × Frame) → Next → Prop where
  | invalid : Published w ks none .undefined
  | done (same : PrefixEq w.params.length logical f.slots) :
      Published w ks (some (ok,f)) (leave ok logical f.heap ks)

include c a in
theorem success (start : Closed w s) (done : t.read = j.count ∧ t.written = j.written p) (shown : Shown p st) :
    ∃ out, Passage find Packed.portable 3 (running p w s ks t st.heap) out ∧ Published w ks (p.complete j w s (true,st)) out := by
  have head := decideNext (ks:=ks) (m:=st.heap) c a t
  rw [done.1,if_neg (Nat.lt_irrefl _)] at head
  have pass := head.then_ (suffix c a t)
  rw [positive c a start shown]
  exact ⟨_,pass,.done (ByteCopy.same_outputs done.2)⟩

include c a in
theorem failure (start : Closed w s) (shown : Shown p st) :
    ∃ out, Passage find Packed.portable 1 (point w s ks p.binding.site.no t st.heap) out ∧
      Published w ks (p.complete j w s (false,st)) out := by
  rw [negative c a start shown]
  exact ⟨_,exit_ c.finish.2.2.2,.done (equal t)⟩

end ViveProofs.Renderer.Views.Mapping
