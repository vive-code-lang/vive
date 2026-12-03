-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Supplier
import ViveProofs.Expressions.Progress.Seal

/-! On a typed deployment the source and Reference invocations both
    make progress. Each completed invocation has the other program's
    answer. With a functional provider this also equates divergence. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical (resultWidth)
open Lexical.Borrowed (Actuals Certificate start)
open ViveProofs.Divergence (Configuration Diverges CanBlock)

def entry (q : CheckedProc) (xs : Actuals) (m : Memory) (h : σ) : Configuration σ :=
  ⟨start q xs (resultWidth q),[],m,h⟩

section
variable {enabled nominal : Bool} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  (c : Certificate p g name target denials enabled nominal format)
  (h : Lexical.SmallStep.Inputs c xs)
  (service : Supplier g enabled oracle)
include c h service

theorem prepared : Lexical.SmallStep.Ready ((p.serial policy denials).on (.host enabled oracle)) name xs world :=
  Lexical.SmallStep.hosted_ready c h (fun _ => service.conforms) service.responsive

theorem complete_iff :
    Lexical.SmallStep.Converges ((p.serial policy denials).on (.host enabled oracle)) name xs (mem,state) ↔
      Complete g policy oracle (entry c.entry.proc xs mem state) := by
  let m := c.entry.serial policy
  have width : start c.entry.proc xs (resultWidth c.entry.proc) = m.frame xs := by rw [c.entry.valid.abi.width]; rfl
  have available : enabled → Lexical.HostFrame.conforms g oracle := fun _ => service.conforms
  constructor
  · rintro ⟨val,⟨s,z⟩,done⟩
    obtain ⟨slots,ran,_⟩ := m.host_forward (policy := policy) (c.closed.serial policy) available rfl h.fits done
    rw [←width] at ran
    exact ⟨_,s,z,ran⟩
  · rintro ⟨ret,s,z,done⟩
    change Provider.Execution g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem state ret s z at done
    rw [width] at done
    obtain ⟨val,_,ran,_⟩ := m.host_backward (c.closed.serial policy) available rfl h.fits h.1 done
    exact ⟨val,(s,z),ran⟩

variable (w : Worker g target)
include w

theorem live : ¬ CanBlock g policy oracle (start c.entry.proc xs (resultWidth c.entry.proc)) [] mem state := by
  apply unblocked
  intro f ks m host path
  have next := w.prepared c.selected (typed c h.1) service.supplied path
  cases enabled
  · cases next with
    | step go => exact ⟨_,_,.ordinary go⟩
    | request site prep found native _ =>
      exact (no_request c h.1 h.fits path ⟨_,_,_,_,_,_,_,_,_,_,site,prep,found,native⟩).elim
  · exact next.reply (service.ready rfl _ _)

theorem deterministic (fixed : Provider.Functional oracle) :
    Lexical.SmallStep.Diverges ((p.serial policy denials).on (.host enabled oracle)) name xs (mem,state) ↔
      Diverges g policy oracle (entry c.entry.proc xs mem state) := by
  letI := single (oracle := oracle) fixed enabled
  have r := Lexical.SmallStep.Ready.diverges_iff (prepared (policy := policy) (world := (mem,state)) c h service)
  exact r.trans ((not_congr (complete_iff c h service)).trans (unending_iff (oracle := oracle) (x := entry c.entry.proc xs mem state) (live c h service w) fixed).symm)

end

section
variable {nominal : Bool} {policy : RunPolicy}
  (c : Certificate p g name target denials false nominal format)
  (h : Lexical.SmallStep.Inputs c xs)
include c h

theorem complete_local :
    Lexical.SmallStep.Converges (p.serial policy denials) name xs mem ↔
      Complete g policy Provider.closed (entry c.entry.proc xs mem ()) := by
  rw [←complete_iff c h Supplier.closed]
  simp [Lexical.SmallStep.Converges,Lexical.Borrowed.Program.produces_keep,Lexical.Borrowed.keep]

theorem ordinary_iff (w : Worker g target) :
    Lexical.SmallStep.Diverges (p.serial policy denials) name xs mem ↔
      Diverges g policy Provider.closed (entry c.entry.proc xs mem ()) := by
  have r := Lexical.SmallStep.Ready.diverges_iff (Lexical.SmallStep.ready (policy := policy) (mem := mem) c h)
  exact r.trans ((not_congr (complete_local c h)).trans (unending_iff (oracle := Provider.closed) (x := entry c.entry.proc xs mem ()) (live c h Supplier.closed w) Provider.closed_functional).symm)

end

end ViveProofs.Expressions.Progress
