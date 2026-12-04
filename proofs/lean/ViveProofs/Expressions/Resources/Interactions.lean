-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Resources.Interactions.Translation
import ViveProofs.Expressions.Resources.Protocol
import ViveProofs.Expressions.History.Forms
import ViveProofs.Expressions.History.Supply

/-! Every complete divergent native history of the deployed worker
    occurs in the original lexical resource invocation. Either
    the public invocations keep advancing, or a finite prefix
    reaches a framed supplier with the remaining history. The
    converse holds for every such source history and every provider
    satisfying the original typed contracts. -/
namespace ViveProofs.Expressions.Resources
open Vive.Core Vive.Compiler.Correspondence

namespace Interactions
open Reference Lexical.Owned.Exact
open ViveProofs.Expressions.History (Journal Span Tracked CompleteAt replay cut)
open ViveProofs.Ownership.Divergence (Busy Possible)

variable {o u : Provider.Oracle σ} {t : Journal σ}

def Captured (src : Text) (name : String) (policy : RunPolicy) (o : Provider.Oracle σ)
    (args : Slots) (m : Memory) (state : σ) (t : Journal σ) :=
  ∃ value, src.read name = .ok value ∧ meaning value policy o t name args m state

def Compiled (built : Result Checked) (target : String) (policy : RunPolicy) (o : Provider.Oracle σ)
    (args : Slots) (m : Memory) (state : σ) (t : Journal σ) :=
  ∃ input g names q, built = .ok input ∧ input.prepareRoots target = .ok (g,names) ∧
    g.findProc? target = some q ∧ History.Physical.history g policy o ⟨Machine.frame q args,[],m,state⟩ t

theorem compiled_iff (c : Resources.Certificate src built name target) (supplied : c.accepts args o) :
    Captured src name policy o args mem host t ↔ Compiled built target policy o args mem host t := by
  simp [-Checked.findProc?_eq,Captured,c.read,Compiled,c.built,c.selected,c.verified.selected]
  exact verified c.verified supplied.1 supplied.2

theorem history_iff {c : Resources.Certificate src built name target} (proof : Protocol c)
    (supplied : src.accepts name args o) :
    Captured src name policy o args mem host t ↔ Compiled built target policy o args mem host t :=
  compiled_iff c ((c.accepts_iff proof.roles).mp supplied)

theorem histories (c : Resources.Certificate src built name target) (supplied : c.accepts args o) :
    src.diverges policy o name args mem host ↔ ∃ t, Captured src name policy o args mem host t := by
  rw [c.diverges_iff supplied]
  simp only [compiled_iff c supplied]
  simp [-Checked.findProc?_eq,CompiledDiverges,Compiled,c.built,c.selected,c.verified.selected]
  exact History.Physical.all

theorem alternatives (c : Resources.Certificate src built name target) (supplied : c.accepts args o) :
    src.diverges policy o name args mem host ↔
      (∃ calls, Captured src name policy o args mem host (History.entries calls)) ∨
      (∃ calls, Captured src name policy o args mem host (History.stream calls)) := by
  rw [histories c supplied]
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨_,_,_,_,_,_,_,run⟩ := (compiled_iff c supplied).mp h
    rcases History.form (History.ordered run) with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl ⟨_,h⟩
    · exact .inr ⟨_,h⟩
  · rintro (⟨_,h⟩|⟨_,h⟩) <;> exact ⟨_,h⟩

theorem replacement {c : Resources.Certificate src left name first} {d : Resources.Certificate src right name second}
    (a : Protocol c) (b : Protocol d) (valid : src.accepts name args u)
    (run : Compiled left first policy o args m h t) :
    Compiled right second policy u args m h t ↔ History.Offered u t := by
  rw [←history_iff b valid,history_iff a valid]
  simp [-Checked.findProc?_eq,Compiled,c.built,c.selected,c.verified.selected] at run ⊢
  exact History.Process.replace run

end Interactions

end ViveProofs.Expressions.Resources
