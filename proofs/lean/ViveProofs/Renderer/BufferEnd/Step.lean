-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.BufferEnd.Read
import ViveProofs.Renderer.BufferEnd.Store
import Vive.Core.Reference.Primitive

/-! Relate the interpreted endpoint to its selected Core operation.
The item home retains its old representation after transfer into the
vector. The caller's logical item slot becomes vacant. -/
namespace ViveProofs.Renderer.BufferEnd
open Vive Core Core.Native Core.Reference
open C.Compaction (Buffer)
open C.Scalar (Place)
variable {l : Lowering} {out : Compiler.Rendered.Emitted l} {f : Optimizer.Workers.Frame}

structure State (α : Type) where
  buffers : Place → Option (Buffer α)
  items : Place → Option α

def State.buffer (s : State α) (p : Place) (v : Buffer α) :=
  {s with buffers := fun k => if k = p then some v else s.buffers k}

def State.item (s : State α) (p : Place) (v : α) := {s with items := fun k => if k = p then some v else s.items k}

def Packet.run (p : Packet) (s : State α) : Option (String × State α) := do
  let b ← s.buffers p.store
  if p.put then
    if b.len < b.cap then
      let v ← s.items p.item
      return (p.yes,s.buffer p.store (append b v))
  else if b.len != 0 then
    let next := shorten b
    let old ← next.data next.len
    return (p.yes,(s.buffer p.store next).item p.item old)
  return (p.no,s)

def step (out : Compiler.Rendered.Emitted l) (f : Optimizer.Workers.Frame) (prof : C.Service.Profile) (pc : Nat) (s : State α) :=
  (packet out.unit (l.emitter f) prof pc).bind (·.run s)

variable (d : Linked out f profile pc) {s : State Value}

theorem origin :
    l.render = .ok out.unit ∧ f.proc.code[pc]? = some d.input.code ∧
    ∃ text ∈ out.unit.definitions, ∃ labels tokens,
      C.WorkerSource.functionAt profile text (Compiler.Optimization.Exchange.signature (l.emitter f)) = some labels ∧
        labels.lookup (C.label pc) = some tokens ∧ parse tokens = some d.block :=
  ⟨out.issued,d.selected.site,C.WorkerSource.origin d.parsed⟩

theorem put (op : d.input.put = true) (r : liveAt slots d.input.buf = .ok (.buffer cap xs))
    (value : liveAt slots d.input.value = .ok v) (found : s.buffers d.block.store = some b)
    (supplied : s.items d.block.item = some v) (m : b.Models cap xs) :
    let source := runOp policy slots mem d.input.op
    let target := step out f profile pc s
    if xs.size < cap then
      source = .ok ⟨true,(slots.set! d.input.value none).set! d.input.buf (some (.buffer cap (xs.push v))),mem⟩ ∧
      target = some (C.label d.input.yes,s.buffer d.block.store (append b v)) ∧ (append b v).Models cap (xs.push v)
    else source = .ok ⟨false,slots,mem⟩ ∧ target = some (C.label d.input.no,s) := by
  simp only [Request.op,op,↓reduceIte,put_at r value]
  rw [step,d.parsed]
  by_cases h : xs.size < cap <;>
    simp [h,Packet.run,found,supplied,m.size,m.cap_eq,d.selected.moved,op,d.selected.yes,d.selected.no]
  exact appended m h v

theorem take (op : d.input.put = false) (r : liveAt slots d.input.buf = .ok (.buffer cap xs))
    (found : s.buffers d.block.store = some b) (m : b.Models cap xs) :
    let source := runOp policy slots mem d.input.op
    let target := step out f profile pc s
    match xs.back? with
    | none => source = .ok ⟨false,slots,mem⟩ ∧ target = some (C.label d.input.no,s)
    | some v =>
      source = .ok ⟨true,(slots.set! d.input.buf (some (.buffer cap xs.pop))).set! d.input.value (some v),mem⟩ ∧
      target = some (C.label d.input.yes,(s.buffer d.block.store (shorten b)).item d.block.item v) ∧
        (shorten b).Models cap xs.pop := by
  simp only [Request.op,op,Bool.false_eq_true,↓reduceIte,take_buffer r]
  rw [step,d.parsed]
  cases last : xs.back? with
  | none => simp [Packet.run,found,d.selected.moved,op,empty m last,d.selected.no]
  | some v =>
    obtain ⟨nonzero,lookup,post⟩ := removed m last
    have has : (shorten b).data (shorten b).len = some v := lookup
    simp [Packet.run,found,d.selected.moved,op,Nat.ne_of_gt nonzero,has,post,d.selected.yes]

end ViveProofs.Renderer.BufferEnd
