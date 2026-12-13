-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Results
import ViveProofs.Renderer.Views.ABI.Regions

/-! The public reply has three cases. Refusal ends at the worker's
    final heap. A marked structure carries designated refusal words. On
    success, the source result words are returned in the structure
    or written to the caller's word objects in declaration order. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive.C.Views Public
open Vive.Core.Reference (Memory)
open Renderer.Optimization (Observation)

def Response (w : Wrapper) (h : Caller) (seen : Observation) (final : Memory) (reply : Reply) (heap : Heap) : Prop :=
  match seen with
  | none => False
  | some (false,raw) => reply = refusalReply w (fields w raw) ∧ heap = final.regions
  | some (true,raw) =>
    let values := fields w raw
    Complete w raw ∧
      if w.byValue then reply = Reply.record true values ∧ heap = final.regions
      else reply = Reply.flag true ∧ publish h values final.regions = some heap ∧
        Writes h values (positions w.outputs.length) final.regions heap

def Destinations (w : Wrapper) (h : Caller) (m : Heap) := w.byValue = false → Objects h w.outputs.length m

variable {h : Caller} {w : Wrapper} {m final : Memory} {a : Artifact req source root origin profile}

theorem unique (x : Response w h obs final reply heap) (y : Response w h obs final reply' heap') :
    reply = reply' ∧ heap = heap' := by
  cases obs with
  | none => contradiction
  | some pair =>
    obtain ⟨ok,raw⟩ := pair
    cases ok
    · exact ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩
    · cases value : w.byValue <;> simp only [Response,value,Bool.false_eq_true,↓reduceIte] at x y
      · exact ⟨x.2.1.trans y.2.1.symm,Option.some.inj (x.2.2.1.symm.trans y.2.2.1)⟩
      · exact ⟨x.2.1.trans y.2.1.symm,x.2.2.trans y.2.2.symm⟩

theorem Response.read (out : Response w h (some (true,raw)) final reply heap)
    (ptr : w.byValue = false) (valid : i < w.outputs.length) :
    h.read i heap = some (field raw (w.inputs.length+i)) := by
  simp only [Response,ptr,Bool.false_eq_true,↓reduceIte] at out
  have effect : Writes h (fields w raw) (positions (fields w raw).length) final.regions heap := by
    simpa using out.2.2.2
  simpa [fields,valid] using effect.read (i := i) (by simpa using valid)

theorem Response.view (out : Response w h obs final reply heap) (adm : Admitted h.addresses w.regions)
    (mem : Region.view k edit ∈ w.regions) (inside : i < (h.view k).len.toNat)
    (ptr : h.coord (.view k edit) i = some p) : p.load? heap = p.load? final.regions := by
  cases obs with
  | none => contradiction
  | some pair =>
    obtain ⟨ok,raw⟩ := pair
    cases ok
    · rw [out.2]
    · cases mode : w.byValue <;> simp only [Response,mode,Bool.false_eq_true,↓reduceIte] at out
      · exact out.2.2.2.keepsView adm mode mem inside ptr
      · rw [out.2.2]

theorem finished_of (sig : Signature q.decl w) (errors : w.errors = q.decl.errorSlots w.byValue)
    (body : WorkerReceipt g q vars ok c obs final)
    (adm : Admitted h.addresses w.regions)
    (present : Destinations w h final.regions) :
    ∃ reply heap, finish w h (.returned ok c final.regions) = .returned reply heap ∧
      Response w h obs final reply heap := by
  have value : ∃ xs, obs = some (ok,xs) := by
    obtain ⟨_,eq,_⟩ := body
    exact ⟨_,eq.symm⟩
  obtain ⟨raw,rfl⟩ := value
  simp only [finish,Vive.C.Scalar.StatusTest.boolean]
  cases ok
  · exact ⟨_,final.regions,rejected_of sig errors body,rfl,rfl⟩
  · obtain ⟨supplied,slots⟩ := fields_of sig body
    let values := fields w raw
    simp only [slots,↓reduceIte]
    cases mode : w.byValue
    · have obj := present mode
      have live : Objects h values.length final.regions := by simpa [values] using obj
      have sep : Separate h (positions values.length) := by simpa [values] using separate adm mode obj
      obtain ⟨heap,store,written⟩ := publication live sep
      dsimp only [values] at store written
      rw [length_fields] at written
      exact ⟨.flag true,heap,by simp [accept,mode,store],by simp [Response,mode,supplied,store,written]⟩
    · exact ⟨.record true values,final.regions,by simp [accept,mode,values],
        by simp [Response,supplied,mode,values]⟩

theorem finished (body : a.represents ok c obs final)
    (adm : Admitted h.addresses a.header.wrapper.regions)
    (present : Destinations a.header.wrapper h final.regions) :
    ∃ reply heap, finish a.header.wrapper h (.returned ok c final.regions) = .returned reply heap ∧
      Response a.header.wrapper h obs final reply heap  :=
  finished_of (signature a.layout) a.errors body adm present

end ViveProofs.Renderer.Views.ABI
