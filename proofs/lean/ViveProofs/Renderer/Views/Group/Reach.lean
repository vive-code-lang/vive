-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Scalars
import ViveProofs.Renderer.Views.Loans

/-! Every reachable typed procedure belongs to the checked group.
    Calls resolve to ordinary workers with concrete signatures. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
variable {p : Checked} {unit : C.TranslationUnit} {pc : Nat}

theorem source (f : Member p texts) : p.procs.find? (·.decl.name == f.key.1) = some f.proc := by
  simpa using f.found

theorem callee (im : Image p root sym unit cfg) (caller : f ∈ im.all)
    (hit : f.proc.code[pc]? = some (.step (.call name ts args ws) y n)) :
    ∃ child ∈ im.all, child.key.1 = name ∧ ts = [] := by
  obtain ⟨_,_,rule⟩ := im.call caller hit
  cases rule with
  | plain h => have := atomic h; contradiction
  | loan h => have := Loans.atomic h; contradiction
  | access _ h => have := byteAtom h.1; contradiction
  | field _ h => obtain ⟨_,_,rule,_⟩ := h; have := packedAtom rule; contradiction
  | scalar _ h => have := scalarAtom h; contradiction
  | call f mem path => exact ⟨f,mem,rfl,rfl⟩

theorem reached (im : Image p root sym unit cfg) (here : Vive.Core.Typing.Reached p root notes q pc) :
    ∃ f ∈ im.all, f.proc = q := by
  induction here with
  | enter found => exact ⟨_,im.first,Option.some.inj (im.found.symm.trans found)⟩
  | next _ _ _ prev => exact prev
  | call _ site found _ prev =>
    obtain ⟨f,member,rfl⟩ := prev
    obtain ⟨child,mem,rfl,_⟩ := callee im member site
    exact ⟨child,mem,Option.some.inj (child.found.symm.trans found)⟩
  | callback _ site found cb _ _ prev =>
    obtain ⟨f,member,rfl⟩ := prev
    obtain ⟨child,_,rfl,_⟩ := callee im member site
    cases Option.some.inj (child.found.symm.trans found)
    have h := child.callback
    rw [cb] at h
    contradiction

theorem concrete (im : Image p root sym unit cfg) : Typed.Instantiated p root notes := by
  intro q pc name ts xs ws y z reach site
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  obtain ⟨_,_,_,types⟩ := callee im member site
  exact types

theorem dispatch (im : Image p root sym unit cfg) : Typed.Dispatch p root notes := by
  constructor
  intro q pc name ts xs ws y z target reach site found _
  obtain ⟨f,member,rfl⟩ := reached im reach.reached
  obtain ⟨child,_,rfl,_⟩ := callee im member site
  cases Option.some.inj (child.found.symm.trans found)
  exact child.body

end ViveProofs.Renderer.Views.Group
