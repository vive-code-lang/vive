-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Cursor
import Vive.C.Service.Runtime.Verify

/-!
# Per-mutex state during a service call

Only the holder can inspect or mutate the protected objects.
Lock acquisition reads the current queue or publication state.
The abstract view retains the entry snapshot until release.
-/
namespace Vive.C.Service.Runtime.Mutex

abbrev Memory : Monitor → Type
  | .channel => Queue
  | .publication => Publication

def read : (mon : Monitor) → Frame → Memory mon
  | .channel,f => f.queue
  | .publication,f => f.publication

def bind_ : (mon : Monitor) → Memory mon → Frame → Frame
  | .channel,q,f => {f with queue := q}
  | .publication,p,f => {f with publication := p}

@[simp] theorem project : read mon (bind_ mon memory seed) = memory := by cases mon <;> rfl

structure Call where
  lane : Nat
  method : Method
  code : Program
  input : Frame

def Call.parsed (c : Call) (files : Files) (mode : Bool) (mon : Monitor) :=
  program files mode c.method = some c.code ∧ c.code.mutex = some mon

structure Event where
  call : Call
  answer : Result Outcome

def Event.before (e : Event) (m : Monitor) := read m e.call.input

def Event.after (e : Event) (m : Monitor) : Memory m :=
  match e.answer with
  | .ok (.returned _ f) => read m f
  | _ => e.before m

def Event.valid (e : Event) (files : Files) (mode : Bool) (m : Monitor) :=
  e.call.parsed files mode m ∧ invoke files mode e.call.method e.call.input = some e.answer

inductive Phase (m : Monitor) where
  | vacant (w : Memory m)
  | held (c : Call) (k : Cursor)
  | stopped (store : Memory m) (fault : Fault)

def release (m : Monitor) (e : Event) : Phase m :=
  match e.answer with
  | .error why => .stopped (e.before m) why
  | .ok _ => .vacant (e.after m)

def Phase.owner : Phase m → Option Nat
  | .held c _ => some c.lane
  | _ => none

def Phase.snapshot : Phase m → Memory m
  | .vacant w | .stopped w _ => w
  | .held c _ => read m c.input

def Phase.physical : Phase m → Memory m
  | .vacant w | .stopped w _ => w
  | .held _ k => read m k.frame

def Phase.coherent (files : Files) (mode : Bool) : Phase m → Prop
  | .vacant _ | .stopped .. => True
  | .held c k => c.parsed files mode m ∧ k.value c.code = c.code.run c.input

theorem Phase.unlocked {s : Phase m} (free : s.owner = none) : s.physical = s.snapshot := by
  cases s <;> first | rfl | contradiction

theorem released : (release m e).snapshot = e.after m := by cases h : e.answer <;> simp [release,Phase.snapshot,Event.after,h]

theorem coherent_release : (release m e).coherent files mode := by
  cases h : e.answer <;> simp [release,Phase.coherent,h]

end Vive.C.Service.Runtime.Mutex
