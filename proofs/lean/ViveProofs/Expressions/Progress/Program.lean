-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Interruption
import ViveProofs.Expressions.Progress.Supplier

/-! The same requests can block, and the same completed invocations
    can return. For a functional provider the remaining behavior is
    one infinite execution, including infinite recursive descent. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (resultWidth)
open Lexical.Borrowed (Actuals Certificate start)
open ViveProofs.Divergence (Configuration Diverges CanBlock)

def entry (q : CheckedProc) (xs : Actuals) (m : Memory) (h : σ) : Configuration σ :=
  ⟨start q xs (resultWidth q),[],m,h⟩

section
variable {enabled nominal : Bool} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  (c : Certificate p g name target denials enabled nominal format arbiter)
  (h : Lexical.SmallStep.Inputs c xs)
  (service : Lexical.Launch.supplies g arbiter (enabled → Lexical.HostFrame.conforms g oracle))
include c h service

theorem complete_iff :
    Lexical.SmallStep.Converges ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs (mem,state) ↔
      Complete g policy oracle (entry c.entry.proc xs mem state) := by
  let m := c.entry.serial policy
  have width : start c.entry.proc xs (resultWidth c.entry.proc) = m.frame xs := by rw [c.entry.valid.abi.width]; rfl
  constructor
  · rintro ⟨val,⟨s,z⟩,done⟩
    obtain ⟨slots,ran,_⟩ := m.host_forward (policy := policy) (c.closed.serial policy) service rfl h.fits done
    rw [←width] at ran
    exact ⟨_,s,z,ran⟩
  · rintro ⟨ret,s,z,done⟩
    change Provider.Execution g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem state ret s z at done
    rw [width] at done
    obtain ⟨val,_,ran,_⟩ := m.host_backward (c.closed.serial policy) service rfl h.fits h.1 done
    exact ⟨val,(s,z),ran⟩

theorem deterministic (unique : Provider.Functional oracle) :
    Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host enabled oracle arbiter)) name xs (mem,state) ↔
      Diverges g policy oracle (entry c.entry.proc xs mem state) := by
  rw [Lexical.SmallStep.divergence_iff (fixed (oracle := oracle) unique enabled arbiter),complete_iff c h service,blocks_iff c h service]
  exact (classified (oracle := oracle) (s := entry c.entry.proc xs mem state) unique).symm

end

section
variable {nominal : Bool} {policy : RunPolicy}
  (c : Certificate p g name target denials false nominal format)
  (h : Lexical.SmallStep.Inputs c xs)
include c h

theorem complete_local :
    Lexical.SmallStep.Converges (p.serial policy denials) name xs mem ↔
      Complete g policy Provider.closed (entry c.entry.proc xs mem ()) := by
  rw [←complete_iff c h (by simp [Lexical.Launch.supplies])]
  simp [Lexical.SmallStep.Converges,Lexical.Borrowed.Program.produces_keep,Lexical.Borrowed.keep]

theorem live {oracle : Provider.Oracle σ} : ¬CanBlock g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem state := by
  rw [←pending_iff c h (by simp [Lexical.Launch.supplies])]
  exact Lexical.SmallStep.Requested.closed c h

theorem ordinary_iff :
    Lexical.SmallStep.Diverges (p.serial policy denials) name xs mem ↔
      Diverges g policy Provider.closed (entry c.entry.proc xs mem ()) := by
  have r := Lexical.SmallStep.Ready.diverges_iff (Lexical.SmallStep.ready (policy := policy) (mem := mem) c h)
  exact r.trans ((not_congr (complete_local c h)).trans (unending_iff (oracle := Provider.closed) (x := entry c.entry.proc xs mem ()) (live c h) Provider.closed_functional).symm)

end

end ViveProofs.Expressions.Progress
