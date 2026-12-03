-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI
import Vive.Core.Reference.Library.Bytes.Access.Provider

/-! # The mutable-byte provider at the C boundary

    Match the ordinary provider to its independent operation contract
    and inspect the actual C export. `Service.call` applies to every
    admitted caller. `Service.retained` covers a successful store
    followed by refusal. The caller sees its byte edit and retains
    the old pointer result, even within the same allocation. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference
open Renderer.Optimization (Completed)

theorem completed_prefix {q : CheckedProc} {s out : Slots} (arity : out.size = q.decl.args.length)
    (body : Library.Returns p policy fuel (Machine.frame q s) m ok out final) :
    Completed p q policy s m (some (ok,out.toList)) final := by
  obtain ⟨slots,run,prefix_⟩ := body
  have equal : (List.range q.decl.args.length).map (fun i => slots[i]!) = out.toList := by
    apply List.ext_getElem
    · simp [arity]
    intro i hi hj
    have fit : i < out.size := by simpa using hj
    simp only [List.getElem_map,List.getElem_range,prefix_.read i fit,getElem!_pos out i fit]
    rfl
  exact ⟨fuel,_,run,by simp only [Compiler.Optimization.observed,equal]⟩

namespace Access
open Library.Bytes.Access (Operation Probe Answer)
open C.Views (Descriptor Heap)
open C.Views.Public (Wrapper)
open ABI (Caller Reply)

structure Service (a : Artifact req source root) (op : Operation) where
  worker : op.Certificate source a.original
  count : a.header.wrapper.outputs.length = 1

def service? (a : Artifact req source root) (op : Operation) : Option (Service a op) := do
  if count : a.header.wrapper.outputs.length = 1 then
    return ⟨← op.certify? source a.original,count⟩
  else none

def arguments (op : Operation) (d : Descriptor) (i v : UInt64) : List C.Views.Value :=
  match op with
  | .length => [.view d]
  | .load => [.view d,.word i]
  | .store | .writeThenRefuse => [.view d,.word i,.word v]

def query (m : Memory) (d : Descriptor) (i v : UInt64) : Probe := ⟨{},m,ABI.viewOf d,i,v⟩

/-- On success the public call returns one word. Its pointer form
    publishes the bytes into the result object. Refusal preserves the
    worker's final heap and the initial value of that object. -/
def ReplyTo (w : Wrapper) (h : Caller) (m : Memory) (x : Answer) (reply : Reply) (heap : Heap) :=
  if x.success then
    if w.byValue then reply = Reply.record true [x.value] ∧ heap = x.final.regions
    else reply = Reply.flag true ∧ ABI.publish h [x.value] x.final.regions = some heap ∧ h.read 0 heap = some x.value
  else reply = ABI.decline w ∧ heap = x.final.regions ∧ (w.byValue = false → h.read 0 heap = h.read 0 m.regions)

variable {a : Artifact req source root} {h : Caller} {m : Memory} {op : Operation} {d : Descriptor} {i v : UInt64}

private theorem slots (got : h.inputs = arguments op d i v) :
    h.logical 1 = op.slots (query m d i v) none := by
  cases op <;> simp [ABI.Caller.logical,got,arguments,Operation.slots,query,ABI.logical,Library.Bytes.view,Library.word]

private theorem arity (service : Service a op) (ok : ABI.Supplied a.header.wrapper h m)
    (got : h.inputs = arguments op d i v) (word : UInt64) :
    (op.slots (query m d i v) (Library.word word)).size = a.original.decl.args.length := by
  rw [(ABI.signature a.header.layout).arity,service.count,←ok.args.size,got]
  cases op <;> rfl

private theorem result (service : Service a op) (ok : ABI.Supplied a.header.wrapper h m)
    (got : h.inputs = arguments op d i v) (word : UInt64) :
    ABI.fields a.header.wrapper (op.slots (query m d i v) (Library.word word)).toList = [word] := by
  unfold ABI.fields
  rw [service.count,←ok.args.size,got]
  cases op <;> rfl

private theorem respond {w : Wrapper} (x : Answer) (adm : C.Views.Admitted h.addresses w.regions)
    (one : w.outputs.length = 1) (fieldEq : ABI.fields w raw = [x.value])
    (effect : ABI.Effect w h m (some (x.success,raw)) x.final reply heap) : ReplyTo w h m x reply heap := by
  have reply_ := effect.publication
  cases status : x.success <;> simp only [status,ABI.Response,ReplyTo,Bool.false_eq_true,↓reduceIte] at reply_ ⊢
  · obtain ⟨rfl,rfl⟩ := reply_
    exact ⟨rfl,rfl,fun ptr => ABI.read_preserved adm effect.worker ptr (by simp [one])⟩
  · rw [fieldEq] at reply_
    cases mode : w.byValue <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at reply_ ⊢
    · obtain ⟨_,flag,upload,write⟩ := reply_
      have written : ABI.Writes h [x.value] (ABI.positions [x.value].length) x.final.regions heap := by simpa [one] using write
      exact ⟨flag,upload,written.read (i := 0) (by simp)⟩
    · exact reply_.2

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
include rt in
theorem Service.call (service : Service a op) (ok : ABI.Supplied a.header.wrapper h m)
    (got : h.inputs = arguments op d i v) :
    ∃ fuel reply heap, ABI.run a.product clang header macros fuel h m.regions = .returned reply heap ∧
      ReplyTo a.header.wrapper h m (op.answer (query m d i v)) reply heap := by
  let x := query m d i v
  have execution := service.worker.exec x (Nat.le_refl _)
  have src := completed_prefix (arity service ok got _) execution
  have input : h.logical a.header.wrapper.outputs.length = op.slots x none := by rw [service.count,slots got]
  rw [←input] at src
  obtain ⟨fuel,reply,heap,run,effect⟩ := ABI.returns a rt macros ok src
  exact ⟨fuel,reply,heap,run,respond _ ok.admitted service.count (result service ok got _) effect⟩

include rt in
theorem Service.retained (service : Service a .writeThenRefuse) (ok : ABI.Supplied a.header.wrapper h m)
    (got : h.inputs = [.view d,.word i,.word v]) (within : i < d.len) (width : v ≤ 255) :
    ∃ fuel heap, d.store? m.regions i v.toUInt8 = some heap ∧
      ABI.run a.product clang header macros fuel h m.regions = .returned (ABI.decline a.header.wrapper) heap ∧
      (a.header.wrapper.byValue = false → h.read 0 heap = h.read 0 m.regions) := by
  obtain ⟨fuel,reply,heap,run,out⟩ := service.call rt macros ok got
  have fits : (query m d i v).storable := by
    exact decide_eq_true ⟨UInt64.lt_iff_toNat_lt.mp within,width⟩
  simp only [Operation.answer,fits,↓reduceIte,ReplyTo,Bool.false_eq_true] at out
  obtain ⟨rfl,rfl,unchanged⟩ := out
  refine ⟨fuel,_,?_,run,unchanged⟩
  have mode : 0 < a.header.wrapper.inputs.length := by rw [←ok.args.size,got]; simp
  have arg := ok.args.supplied 0 _ (.view d) (List.getElem?_eq_getElem mode) (by simp [got])
  have same := arg.holds
  cases same with
  | view enc live =>
    have hit : i.toNat < (ABI.viewOf d).length := UInt64.lt_iff_toNat_lt.mp within
    exact enc.store (live.live hit) hit _

end Access
end ViveProofs.Renderer.Views
