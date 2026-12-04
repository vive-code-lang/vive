-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Outcomes

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)

open Vive.C.Scalar.Foreign (Words)
open WordService (Generator build)
variable {α σ : Type}

abbrev Template := String → Words → Option (Bool × (Nat → UInt64))
def sampler (f : Template) : Generator Unit := fun name args _ => (f name args,())
def words (frames : Vive.Core.Native.ScalarC.Hosted.Catalog) (f : α → Template) : Family α := fun a => build frames (sampler (f a))

variable {frames : Vive.Core.Native.ScalarC.Hosted.Catalog} {f : α → Template} {g : Generator σ}

theorem valid (layout : WordService.covers frames p) (f : α → Template) : Valid (words frames f) p names where
  memory := fun _ => WordService.portable _
  succeeds := fun _ _ _ _ _ => WordService.ok ..
  members := fun _ => WordService.realizes layout _

def Admits (f : α → Template) (g : Generator σ) := ∀ name args state, ∃ a, f a name args = (g name args state).1

theorem admitted [Inhabited α] (h : Admits f g) : Selects (words frames f) (build frames g) := by
  intro leaf args m host v y run
  cases leaf <;> try (cases run; exact ⟨default,rfl⟩)
  case external name =>
    simp only [words,build,WordService.poll] at *
    cases ps : frames name <;> simp only [ps] at *
    · cases run; exact ⟨default,rfl⟩
    rename_i ports
    obtain ⟨a,eq⟩ := h name (Vive.Core.Native.ScalarC.Hosted.arguments ports args) host
    refine ⟨a,?_⟩
    have value := (Prod.mk.inj (Except.ok.inj run)).1
    simp only [WordService.fill,sampler,eq] at *
    rw [value]

/-- Freeze only the input to the callback's decision rule.
    Each call may choose its own admissible supplier state. -/
def choices (g : Generator σ) : σ → Template := fun s name args => (g name args s).1

theorem admits (g : Generator σ) : Admits (choices g) g := fun _ _ h => ⟨h,rfl⟩

variable {β : Type} {src : Result β} {meaning : β → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (layout : WordService.covers frames c.graph) (plan : c.workers.Protected xs)
include c ok layout plan

/-- Per-call word contracts cover shared state and competing
    polls of the same native symbol. The physical schedule's
    returned packet and program memory are preserved. -/
theorem word_contract [Inhabited α] : YieldsWith (words frames f) (src.map meaning) name pol xs m v n ↔
    Observable (words frames f) compiled target cfg pol xs m v n :=
  outcomes c ok (valid layout _) plan

theorem stateful [Inhabited σ] {g : Generator σ} (got : Occurs compiled target (driver (build frames g)) cfg pol xs m h v n k) :
    YieldsWith (words frames (choices g)) (src.map meaning) name pol xs m v n :=
  contained (g := build frames g) c ok (valid layout _) plan (admitted (admits g)) got

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
