-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Checked
import ViveProofs.CoreSyntax.Policy.Children.Worker

/-! Omission selects a prefix of the caller's authored formals.
    In the generated frame, a leading exclusive child occupies
    several physical slots. The available ordinary prefix ends
    before the backing owner and its coordinates. -/
namespace ViveProofs.CoreSyntax.Policy.Children.Implicit
open Vive.Core
open Transport (Choice)

theorem available (d : Proc) (h : d.childWindows = []) :
    ValueInputs.bindings d = d.args.map fun x => (x.binding.map FormalBinding.name).getD x.name := by
  simp [ValueInputs.bindings,h]

theorem hidden (d : Proc) (h : d.childWindows ≠ []) : ValueInputs.bindings d = [] := by
  simp [ValueInputs.bindings,h]

theorem empty (c : Choice p scope methods d ln inv) (window : d.childWindows ≠ [])
    (omitted : inv.binding.operands = none) : c.inputs = [] ∧ c.decl.args = [] ∧ c.actuals = [] := by
  obtain ⟨len,h|⟨_,args⟩⟩ := c.arguments
  · rw [omitted] at h
    contradiction
  rw [hidden d window,List.take_nil] at args
  have no : c.actuals = [] := List.eq_nil_of_length_eq_zero (by rw [c.arity,args]; rfl)
  exact ⟨args,List.eq_nil_of_length_eq_zero (by rw [←len,no]; rfl),no⟩

theorem invocation (ok : Check.Elaboration.prepareCall p scope methods d visible b ln pc inv matches_ = .ok out)
    (window : d.childWindows ≠ []) (omitted : inv.binding.operands = none) :
    ∃ c : Choice p scope methods d ln inv, c.decl.args = [] ∧
      Transport.Issued (Transport.stream b) (Transport.stream out) (Transport.annotated c.decl {ln with content := .invoke inv}) (.call c.target.name c.types [] []) := by
  obtain ⟨c,issued⟩ := Transport.invocation ok
  obtain ⟨_,formals,z⟩ := empty c window omitted
  rw [Choice.op,z] at issued
  exact ⟨c,formals,issued⟩

theorem windows {o : Admission.Origin} (s : Diagnostics.Sites.Path o) :
    s.matched.childWindows = s.input.childWindows := by
  have first := congrArg Proc.childWindows (Admission.dispatch_frame s.dispatch)
  have next := congrArg Proc.childWindows (Admission.matched_frame s.match_).1.header
  exact next.trans first

theorem checked {o : Admission.Origin} {s : Diagnostics.Sites.Path o} (r : Transport.Route s q i src)
    (hidden_ : s.input.childWindows ≠ []) (omitted : r.invocation.binding.operands = none) :
    r.choice.decl.args = [] ∧ Transport.StepAt q.decl q.code r.pc r.row
      (.call r.choice.target.name r.choice.types [] []) := by
  obtain ⟨_,decl,none_⟩ := empty r.choice (by rwa [windows]) omitted
  exact ⟨decl,by simpa [none_] using r.output⟩

end ViveProofs.CoreSyntax.Policy.Children.Implicit
