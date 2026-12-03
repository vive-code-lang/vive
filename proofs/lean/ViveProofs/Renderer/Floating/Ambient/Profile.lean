-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Ambient.File
import ViveProofs.Arithmetic.Ambient.Environment

/-!
# Mathematical profile of a rendered ambient call

A parsed C definition executes a checked numeric instruction at the
caller’s current rounding mode with its input and output subnormal
controls. A returning call either refuses before touching any floating
state, or publishes exactly one permitted mathematical answer and
accumulates the exceptions of that event. A fully masked environment
always yields an ordinary response. The target assumption is the
declared numerical profile for primitive C floating operations.
-/

namespace ViveProofs.Renderer.Floating.Ambient

open Vive.IEEE.Ambient
open Vive.C.Floating.Ambient
open Vive.Core.Native.FloatingC.Ambient (Certificate)
open Arithmetic.Ambient
open Vive.C.Scalar (Store)

def Outcome (policy : Profile) (op : Instruction) (xs : List UInt64) (store : Store) (st : State)
    (ok : Bool) (next : Store) (after : State) :=
  (op.prepare xs = some .refuse ∧ ok = false ∧ next = store ∧ after = st) ∨
  ∃ e v, op.prepare xs = some (.invoke e) ∧ allowed policy st e ∧ Delivered st.subnormals st.mode e v ∧
    ok = true ∧ next = Vive.C.Scalar.put store op.inputs.length (object op.output v) ∧ after = advance policy st e

theorem profiled_iff (c : Certificate p texts name sym) (policy : Profile)
    (ready : Ready c.adapter.operation args store xs) :
    c.adapter.Run (service policy) store st ok next after ↔ Outcome policy c.adapter.operation xs store st ok next after := by
  rw [effects_iff c _ ready]
  have valid := ((frame_iff _).mp ready.logical).1
  simp only [exec_iff valid]
  constructor
  · rintro ⟨v,r,rfl,rfl⟩
    rcases r with ⟨denied,rfl,same⟩ | ⟨e,w,prep,on,answer,rfl,step⟩
    · exact .inl ⟨denied,rfl,rfl,same⟩
    · exact .inr ⟨e,w,prep,on,answer,rfl,rfl,step⟩
  · rintro (⟨denied,rfl,rfl,same⟩ | ⟨e,w,prep,on,answer,rfl,rfl,step⟩)
    · exact ⟨none,.inl ⟨denied,rfl,same⟩,rfl,rfl⟩
    · exact ⟨some w,.inr ⟨e,w,prep,on,answer,rfl,step⟩,rfl,rfl⟩

theorem masked (c : Certificate p texts name sym) (policy : Profile)
    (ready : Ready c.adapter.operation args store xs) (ordinary : st.enabled = {}) :
    ∃ ok next after, c.adapter.Run (service policy) store st ok next after := by
  have valid := ((frame_iff _).mp ready.logical).1
  obtain ⟨out,after,step⟩ := progress (policy := policy) valid ordinary
  exact ⟨_,_,after,(effects_iff c _ ready).mpr ⟨out,step,rfl,rfl⟩⟩

theorem controls (h : Adapter.Run a (service policy) store st ok next after) :
    after.mode = st.mode ∧ after.subnormals = st.subnormals ∧ after.enabled = st.enabled ∧ ∀ f, st.sticky.raised f → after.sticky.raised f := by
  obtain ⟨_,_,_,⟨_,_,_,run⟩,_⟩ := h
  exact behavior run

theorem trap (c : Certificate p texts name sym) (policy : Profile)
    (ready : Ready c.adapter.operation args store xs) (event : c.adapter.operation.prepare xs = some (.invoke e))
    (enabled : (conditions policy st.subnormals st.mode e).raised f) (active : st.enabled.raised f) :
    ¬ c.adapter.Run (service policy) store st ok next after := by
  rw [profiled_iff c policy ready]
  rintro (⟨deny,_⟩ | ⟨_,_,prep,safe,_⟩)
  · rw [event] at deny
    cases deny
  · cases Action.invoke.inj (Option.some.inj (event.symm.trans prep))
    exact safe f ⟨enabled,active⟩

end ViveProofs.Renderer.Floating.Ambient
