-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Singles
import Vive.Core.Native.ObjectC.Group.Image
import ViveProofs.Renderer.Objects.Active
import Vive.Core.Reference.Typing.Calls

namespace ViveProofs.Renderer.Objects.Group
open Vive Vive.Core Reference Native ObjectC.Group
variable {p : Checked} {unit : C.TranslationUnit} {pc : Nat}

theorem source (f : Member p texts) : p.procs.find? (·.decl.name == f.key.1) = some f.proc := by
  simpa using f.found

theorem supported (pass : permitted a ctx pc t y n op) : Views.atom op := by
  obtain ⟨_,_,h,_⟩ := pass
  have form := h.2.2.2
  unfold field at form
  split at form <;> first | rfl | contradiction

theorem callee (im : Image p root sym unit) (caller : f ∈ im.all) (vis : ProcFlow.Visited f.proc.code pc)
    (hit : f.proc.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ∃ child ∈ im.all, child.key.1 = name ∧ ts = [] := by
  obtain ⟨_,_,rule⟩ := im.site caller vis hit (by intro h; cases h)
  cases rule with
  | simple form _ => have := permittedOne form; contradiction
  | packed _ h _ => have := supported h; contradiction
  | field h _ => cases h
  | numeric _ _ _ _ step_ => have := step_.writes; contradiction
  | array _ _ h => cases h
  | access h _ => cases h
  | atom _ h => have := Objects.allowed h; contradiction
  | call f mem path _ => exact ⟨f,mem,rfl,rfl⟩

theorem reached (im : Image p root sym unit) (here : Vive.Core.Typing.Reached p root notes q pc) :
    ∃ f ∈ im.all, f.proc = q := by
  induction here with
  | enter found => exact ⟨_,im.first,Option.some.inj (im.named.symm.trans found)⟩
  | next _ _ _ prev => exact prev
  | call prior site found _ prev =>
    obtain ⟨f,member,rfl⟩ := prev
    obtain ⟨child,mem,rfl,_⟩ := callee im member (Typed.Calls.visited prior) site
    exact ⟨child,mem,Option.some.inj (child.found.symm.trans found)⟩
  | callback prior site found cb _ _ prev =>
    obtain ⟨f,member,rfl⟩ := prev
    obtain ⟨child,_,rfl,_⟩ := callee im member (Typed.Calls.visited prior) site
    cases Option.some.inj (child.found.symm.trans found)
    have h := child.callback
    rw [cb] at h
    contradiction

theorem concrete (im : Image p root sym unit) : Typed.Instantiated p root notes := by
  intro q pc name ts xs ws y z reach site
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  obtain ⟨_,_,_,types⟩ := callee im member (Typed.Calls.visited reach.reached) site
  exact types

theorem dispatch (im : Image p root sym unit) : Typed.Dispatch p root notes := by
  constructor
  intro q pc name ts xs ws y z target reach site found _
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  obtain ⟨child,_,rfl,_⟩ := callee im member (Typed.Calls.visited reach.reached) site
  cases Option.some.inj (child.found.symm.trans found)
  exact child.body

end ViveProofs.Renderer.Objects.Group
