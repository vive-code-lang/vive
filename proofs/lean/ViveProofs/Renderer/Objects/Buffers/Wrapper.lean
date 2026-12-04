-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Buffers.Factory
import ViveProofs.Renderer.Workers.WordStorage

namespace ViveProofs.Renderer.Objects.Buffers
open Vive C.Resources Core.Native.ObjectC.Buffers Compiler.Rendered.BufferFactories
open C.Scalar (Store Status)

def publication (ok : Bool) (n : UInt64) (caller : Store) (dest : Nat) : Status :=
  .returned ok (if ok then C.Scalar.put caller dest ⟨.u64,some n.toNat,true⟩ else caller)

theorem staged (call_ : Factory.ScalarCall a) (out : caller dest = some ⟨.u64,old,true⟩) (ok : Bool) :
    a.finish dest caller (.returned ok (Factory.stage (if ok then some n else none))) =
      publication ok n caller dest := by
  have len : a.inputs.length = 1 := by simpa using congrArg List.length call_.1
  cases ok <;> simp [guard,publication,C.Scalar.Adapter.finish,C.Scalar.Adapter.publish,Factory.stage,
    call_.2.1,out,len,Workers.word_cast]

/-- The public adapter invokes the named worker with the incoming
    count. The designated scalar in the caller's store changes
    precisely on the source's successful return. -/
theorem publicCall (c : Export graph root name u) (grow : Growth.checked header) (lib : Header.Checked header)
    (allocator : Authorizes c.worker.script policy m alloc n) (out : caller dest = some ⟨.u64,old,true⟩) :
    let code := c.worker.script
    let ok := succeeds code policy m n
    Result c.worker policy m n ∧ Factory.invoke u name header addr alloc n dest caller =
      some (publication ok n caller dest,effect code policy m alloc n) := by
  obtain ⟨source,run_⟩ := worker (addr := addr) c.worker grow lib allocator
  refine ⟨source,?_⟩
  simp [guard,Factory.invoke,c.definition,if_pos c.scalar,run_]
  have h := staged (n := n) c.scalar out (succeeds c.worker.script policy m n)
  cases ok : succeeds c.worker.script policy m n <;> simpa [effect,ok] using h

/-- At the ordinary public compiler entry point: every hook realizes
    the source behavior for its observed allocation policy. -/
theorem issued (i : Issued req p name) (grow : Growth.checked header) (lib : Header.Checked header)
    (out : caller dest = some ⟨.u64,old,true⟩) :
    let c := i.artifact.publicCall
    req.emit p name = .ok i.artifact.product ∧
    ∃ policy, Result c.worker policy m n ∧ Factory.invoke i.artifact.product.unit req.symbol header addr alloc n dest caller =
      some (publication (succeeds c.worker.script policy m n) n caller dest,effect c.worker.script policy m alloc n) :=
  ⟨i.artifact.emitted,observed alloc m n i.artifact.publicCall.worker.script.target.width,
   publicCall i.artifact.publicCall grow lib (fun _ => available ..) out⟩

end ViveProofs.Renderer.Objects.Buffers
