-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Identity

/-! Evaluate the conditional path on the actual named caller
    word. The chosen kernel is specialized only after its guard
    has been established. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
variable {find : Program.Resolver} {w : Worker} {p : Plan} {j : Job} {s : Slots}
variable (c : Check find w p) (a : Inputs w s p j)

def fires (f : Faster) (cap : Option UInt64) := !f.whenZero.isSome || cap == some 0

include a in
private theorem enabled_ (h : C.Views.Mapping.sameGuard f p) :
    f.enabled w.vars s = some (fires f j.cap) := by
  obtain x|x := h
  · simp [Faster.enabled,fires,x]
  · have v := a.captured
    cases e : p.binding.captured with
    | none => simp [Faster.enabled,fires,x,e]
    | some pair =>
      obtain ⟨tmp,var⟩ := pair
      simp only [Binding.value,e] at v
      obtain ⟨y,read,eq⟩ := Option.map_eq_some'.mp v
      simp [Faster.enabled,fires,x,e,read,←eq]

structure Selected (f : Method find w p) (j : Job) (t : Faster) : Prop where
  picked : p.faster = some t
  shape : reversible t f
  call : Passes f j.cap

include a in
theorem choose (static : eligible c.method) :
    p.path? w.vars s = some none ∨ ∃ f, p.path? w.vars s = some (some f) ∧ Selected c.method j f := by
  cases h : p.faster with
  | none => exact .inl (by simp [Plan.path?,h])
  | some fast =>
    simp only [eligible,h] at static
    have on := enabled_ a static.2.1
    by_cases used : fires fast j.cap
    · have ok : fast.whenZero.isSome → j.cap = some 0 := by
        intro yes
        simpa [fires,yes] using used
      exact .inr ⟨fast,by simp [Plan.path?,h,on,used],h,static,preserved static ok⟩
    · exact .inl (by simp [Plan.path?,h,on,used])

end ViveProofs.Renderer.Views.Mapping
