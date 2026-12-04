-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Fast

/-! The packed loop keeps its actual most recent sample and captured
    temporary, while the ordinary byte scratch is untouched. It sets
    both counters on successful completion before visiting the two
    physical publication labels. Refusal goes directly to its return. -/
namespace Vive.C.Views.Mapping

def Binding.keep (b : Binding) (vars : Vars) (slots : Slots) (last : Option Reply) : Option Slots := do
  let some x := last | return slots
  let slots ← putWord vars slots (.name b.sample) x.value
  let some (name,_) := b.captured | return slots
  putWord vars slots (.name name) (← x.captured)

def Job.written (j : Job) (p : Plan) := (j.size p * p.guard_.ow).toUInt64

def Plan.counters (p : Plan) (j : Job) (vars : Vars) (s : Slots) := do
  let s ← putWord vars s (.name p.guard_.read) j.count
  putWord vars s (.name p.guard_.written) (j.written p)

def Plan.complete (p : Plan) (j : Job) (w : Worker) (s : Slots) (end_ : Bool × Payload) : Option (Bool × Frame) := do
  let (ok,st) := end_
  let slots ← p.binding.keep w.vars s st.last
  let last ← if ok then do
      let slots ← p.counters j w.vars slots
      let .running last := step w ⟨p.exit,slots,st.heap⟩ | none
      pure last
    else pure ⟨p.binding.site.no,slots,st.heap⟩
  let .returned status slots heap := step w last | none
  return (status,{last with slots,heap})

def Plan.endOf (p : Plan) (j : Job) (w : Worker) (s : Slots) (r : Timed (Bool × Payload)) : Timed (Bool × Frame) :=
  ⟨r.steps,r.result.bind (p.complete j w s)⟩

def Plan.finish (p : Plan) (find : Program.Resolver) (host : ByteIO.Host) (j : Job) (w : Worker) (f : Frame) : Timed (Bool × Frame) :=
  match propose p w, Method.read find w p, p.path? w.vars f.slots with
  | some r, some method, some none =>
    p.endOf j w f.slots (method.walk host j r.limit.steps 0 (j.size p) ⟨f.heap,none⟩)
  | some r, some method, some (some faster) =>
    {p with exit := faster.exit}.endOf j w f.slots (method.direct host j r faster.op f.heap)
  | _,_,_ => .invalid

end Vive.C.Views.Mapping
