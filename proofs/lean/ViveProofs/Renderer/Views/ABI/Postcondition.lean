-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI

/-! Express the ABI observation in terms of an optional ordered list
    of word results, for composing functional library contracts. -/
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

namespace ABI
open C.Views (Admitted Heap Region Descriptor)
open C.Views.Public (Wrapper)

def Answer (w : Wrapper) (h : Caller) (m final : Memory) (output : Option (List UInt64)) (reply : Reply) (heap : Heap)
    (refusal := decline w) : Prop :=
  match output with
  | none => reply = refusal ∧ heap = final.regions ∧
      (w.byValue = false → ∀ i < w.outputs.length, h.read i heap = h.read i m.regions)
  | some xs =>
    if w.byValue then reply = Reply.record true xs ∧ heap = final.regions
    else reply = Reply.flag true ∧ publish h xs final.regions = some heap ∧ ∀ i < xs.length, h.read i heap = some xs[i]!

variable {w : Wrapper} {h : Caller} {m final : Memory}

theorem Effect.answer (fx : Effect w h m (some (ok,raw)) final reply heap) (adm : Admitted h.addresses w.regions) :
    Answer w h m final (if ok then some (fields w raw) else none) reply heap (refusalReply w (fields w raw)) := by
  have out := fx.publication
  cases ok
  · obtain ⟨rfl,rfl⟩ := out
    exact ⟨rfl,rfl,fun mode _ inside => read_preserved adm fx.worker mode inside⟩
  · cases mode : w.byValue <;> simp only [Response,Answer,mode,Bool.false_eq_true,↓reduceIte] at out ⊢
    · have stored : Writes h (fields w raw) (positions (fields w raw).length) final.regions heap := by
        simpa using out.2.2.2
      exact ⟨out.2.1,out.2.2.1,fun _ inside => stored.read inside⟩
    · exact out.2

theorem Response.load (out : Response w h obs final reply heap) (adm : Admitted h.addresses w.regions)
    (input : Region.view k edit ∈ w.regions) {i : UInt64} (bound : i.toNat < (h.view k).len.toNat) :
    (h.view k).load? heap i = (h.view k).load? final.regions i := by
  unfold Descriptor.load?
  cases ptr : (h.view k).at? i with
  | none => rfl
  | some loc => exact out.view adm input bound ptr

end ABI
end ViveProofs.Renderer.Views
