-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Document.Inputs
import ViveProofs.Renderer.Views.ABI.Postcondition

/-! The native ABI observes the whole declared result packet. It
    may publish words into caller storage only after the worker
    has finished editing the view allocations. -/
namespace ViveProofs.Renderer.Views.Document
open Vive Vive.Core Reference
open Compiler.Correspondence.Lexical
open Compiler.Optimization (observed)
open Renderer.Optimization (Observation)
open C.Views (Region Heap Admitted)
open C.Views.Public (Wrapper)
open ABI (Caller Reply Answer)
variable {w : Wrapper} {h : Caller} {m final : Memory} {v : Option Packet}

def packet (w : Wrapper) : Observation → Option Packet
  | some (true,raw) => some (ABI.fields w raw)
  | _ => none

theorem extracted (arity : n = w.inputs.length+w.outputs.length)
    (out : emitted w.inputs.length w.outputs.length v slots) :
    packet w (observed n (.returned v.isSome slots)) = v := by
  cases v with
  | none => rfl
  | some values =>
    have len := out.1 values rfl
    apply congrArg some
    change ABI.fields w ((List.range n).map (fun i => slots[i]!)) = values
    apply List.ext_getElem (by simp [len])
    intro j _ hv
    have pos : w.inputs.length+j < n := by omega
    have val : slots[w.inputs.length+j]? = some (some (.word values[j])) := by
      simpa [hv] using out.2 j (by omega)
    simp [ABI.fields,ABI.field,pos,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,val]

structure Delivery (w : Wrapper) (h : Caller) (m final : Memory) (value : Option Packet) (reply : Reply) (heap : Heap) : Prop where
  edits : Interleaving.Confined (ABI.writable w h) m final
  result : Answer w h m final value reply heap
  views : ∀ {k edit} {i : UInt64}, Region.view k edit ∈ w.regions → i.toNat < (h.view k).len.toNat →
    (h.view k).load? heap i = (h.view k).load? final.regions i

theorem deliver (effect : ABI.Effect w h m obs final reply heap) (ok : Admitted h.addresses w.regions) :
    Delivery w h m final (packet w obs) reply heap := by
  refine ⟨effect.worker,?_,fun input i => effect.publication.load ok input i⟩
  cases obs with
  | none => exact effect.publication.elim
  | some pair =>
    obtain ⟨success,raw⟩ := pair
    cases success <;> exact effect.answer ok

theorem Delivery.status (first : Delivery w h m final v reply heap) (second : Delivery w h' m' final' v reply' heap') :
    reply = reply' := by
  have a := first.result
  have b := second.result
  cases v
  · exact a.1.trans b.1.symm
  · cases mode : w.byValue <;> simp only [Answer,mode,Bool.false_eq_true,↓reduceIte] at a b <;> exact a.1.trans b.1.symm

theorem Delivery.unique (first : Delivery w h m final v reply heap) (second : Delivery w h m final v reply' heap') :
    reply = reply' ∧ heap = heap' := by
  have a := first.result
  have b := second.result
  cases v
  · exact ⟨a.1.trans b.1.symm,a.2.1.trans b.2.1.symm⟩
  · cases mode : w.byValue <;> simp only [Answer,mode,Bool.false_eq_true,↓reduceIte] at a b
    · exact ⟨a.1.trans b.1.symm,Option.some.inj (a.2.1.symm.trans b.2.1)⟩
    · exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

end ViveProofs.Renderer.Views.Document
