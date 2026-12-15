-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Filling
import Vive.Core.Reference.Primitive
import ViveProofs.Renderer.Filling.Memory

namespace ViveProofs.Renderer.Filling
open Vive Core Core.Reference Compiler.Optimization.Filling
open C.Exchange (WordStore Heap)
open C.Filling (Inputs Matches Represents)
variable {l : Native.Lowering} {out : Compiler.Rendered.Emitted l} {f : Optimizer.Workers.Frame} {site : Site}

theorem origin (d : Linked out f pc site profile) :
    let e := l.emitter f
    let ops := d.checked.leaves
    l.render = .ok out.unit ∧ site.binds e d.block ∧
      Compiler.Optimization.Exchange.sourceLeaves e
        ((Compiler.Optimization.Exchange.declarations out).length+1) d.checked.elem [] = some ops.leaves ∧
      ops.Complete (Compiler.Optimization.Exchange.declarations out) ∧ d.block.captures ops.paths ∧
      ∃ text ∈ out.unit.definitions, ∃ labels tokens,
        C.WorkerSource.functionAt profile text (Compiler.Rendered.signature e) = some labels ∧
        labels.lookup (C.label pc) = some tokens ∧ C.Filling.Parser.block tokens = some (d.block,[]) := by
  obtain ⟨text,mem,labels,ts,fn,label,packet⟩ := C.WorkerSource.origin d.decoded
  unfold C.Filling.Parser.packet C.Read.complete at packet
  obtain ⟨⟨block,tail⟩,read,decoded⟩ := Option.bind_eq_some.mp packet
  cases tail <;> cases decoded
  exact ⟨out.issued,d.checked.binds,d.checked.source,d.checked.layout,d.checked.capture,text,mem,labels,ts,fn,label,read⟩

def runAt (d : Linked out f pc site profile) (s : WordStore) (h : Heap β) (phase : Nat) := do
  let b ← readAt out.unit profile (Compiler.Rendered.signature (l.emitter f)) (C.label pc)
  C.Filling.run b s h d.checked.leaves.paths phase

/-- Run the complete selected C statement and the actual Core primitive.
    The representation relation constrains only initialized leaves. -/
theorem execution (d : Linked out f pc site profile) (x : Inputs)
    (root : readBuffer slots site.dst = .ok (x.cap.toNat,xs)) (size : xs.size = x.size.toNat)
    (first : site.first.mapM (readArg slots) = .ok x.first) (stop : readArg slots site.stop = .ok x.stop)
    (offered : liveAt slots site.seed = .ok seed)
    (match_ : Matches x d.block s) (live : Represents d.block d.checked.leaves.paths h xs project)
    (snapshot : ∀ p ∈ d.checked.leaves.paths, h (d.block.ports.leaf none p) = some (project seed p)) :
    (runOp policy slots mem site.op = .ok ⟨false,slots,mem⟩ ∧
      runAt d s h phase = some (C.label site.no,s,h)) ∨
    ∃ ys u v, runOp policy slots mem site.op = .ok ⟨true,slots.set! site.dst (some (.buffer x.cap.toNat ys)),mem⟩ ∧
      runAt d s h phase = some (C.label site.yes,u,v) ∧
        C.Filling.Result d.block x d.checked.leaves.paths project ys s u h v := by
  have typed := C.Filling.agrees (phase := phase) d.checked.capture match_ size live snapshot
  obtain ⟨_,_,_,_,yes,no,_⟩ := d.checked.binds
  simp only [runAt,d.decoded,bind,Option.bind,Site.op,fillRange_at root first stop offered,←yes,←no]
  cases answer : IndexedBuffer.fillRange xs x.cap.toNat (x.first.map UInt64.toNat) x.stop.toNat seed with
  | none =>
    rw [answer] at typed
    exact .inl ⟨rfl,typed⟩
  | some ys =>
    rw [answer] at typed
    obtain ⟨u,v,result,same⟩ := typed
    exact .inr ⟨ys,u,v,rfl,result,same⟩

end ViveProofs.Renderer.Filling
