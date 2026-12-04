-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Linking.Frames

/-! Linking preserves the raising PC and yields its diagnostic in both procedure namespaces. -/
namespace ViveProofs.Diagnostics.Linking
open Vive.Core

open Reference Reference.Machine Vive.Compiler.Correspondence
open Link (Frames Saves Valid Certificate)
variable {p q : Checked} {rename : Link.Renaming} {names : List String}


private def Raised (step : Result Next) (out : Memory) := ∃ msg, step = .ok (.stop (.fault msg) out)

private theorem raised (s : Link.Steps rename names left right mode) : Raised left mem ↔ Raised right mem := by
  cases s <;> simp [Raised]

theorem issue (prior : Provider.Prefix p policy oracle a args initial start f ks mem state)
    (run : advance p policy f ks mem = .ok (.stop (.fault msg) out)) :
    Fault p a policy oracle args initial start f ks mem out state ∧ msg = (siteAt f.proc f.pc).message := by
  have step : Provider.Step p policy oracle f ks mem state (.stop (.fault msg) out) state := .ordinary run
  obtain ⟨hit,rfl,_⟩ := fault_step step
  exact ⟨⟨prior,hit,run⟩,rfl⟩

private theorem found (prior : Provider.Prefix p policy oracle a args initial start f ks mem state)
    (final : Raised (advance p policy f ks mem) out) : Fault p a policy oracle args initial start f ks mem out state := by
  obtain ⟨_,run⟩ := final
  exact (issue prior run).1

/-- The issuing activation corresponds to the same instruction
    position in the linked worker. The suspended call stack, provider
    state, and memories before and after unwinding are coupled. -/
theorem forward (valid : Valid p q rename names mode) (entry : Frames rename names (frame a args) (frame b args) mode)
    (src : Fault p a policy oracle args initial start f ks mem out state) :
    ∃ g ls, Fault q b policy oracle args initial start g ls mem out state ∧
      Frames rename names f g mode ∧ Saves rename names ks ls mode := by
  obtain ⟨g,ls,prior,cur,stack⟩ := reached valid entry src.reached
  have aligned := Link.advance_related (policy := policy) (mem := mem) valid cur stack
  exact ⟨g,ls,found prior ((raised aligned).mp ⟨_,src.unwound⟩),cur,stack⟩

theorem backward (valid : Valid p q rename names mode) (entry : Frames rename names (frame a args) (frame b args) mode)
    (dst : Fault q b policy oracle args initial start g ls mem out state) :
    ∃ f ks, Fault p a policy oracle args initial start f ks mem out state ∧
      Frames rename names f g mode ∧ Saves rename names ks ls mode := by
  obtain ⟨f,ks,prior,cur,stack⟩ := reached_back valid entry dst.reached
  have aligned := Link.advance_related (policy := policy) (mem := mem) valid cur stack
  exact ⟨f,ks,found prior ((raised aligned).mpr ⟨_,dst.unwound⟩),cur,stack⟩

/-- Read the actual location of the destination graph's corresponding
    PC and render that worker's diagnostic. -/
def relocated (q : Checked) (rename : Link.Renaming) (f : Frame) :=
  (q.findProc? (rename f.proc.decl.name)).map fun target => (siteAt target f.pc).message

theorem message (current : Frames rename names f g mode) (found : q.findProc? g.proc.decl.name = some g.proc) :
    relocated q rename f = some (siteAt g.proc g.pc).message := by
  obtain ⟨name,pc,_⟩ := active current
  rw [relocated,←name,found,pc]
  rfl

end ViveProofs.Diagnostics.Linking
