-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Forecast
import ViveProofs.Scheduling.Admission.Dynamic.External.Fallible

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Core.Native.ScalarC.Hosted (Catalog Ports arguments)
open Vive.C.Scalar.Foreign (Words)
namespace WordService
variable {frames : Native.ScalarC.Hosted.Catalog} {ps : Ports}

abbrev Marked (σ : Type) := σ × Option String

def mark (v : Generated σ) (msg : Option String) : Generated (Marked σ) := (v.1,v.2,msg)

/-- Keep the first diagnostic and ask the fallback generator
    for replies from that point on. This supplier is used only
    for a lexical trial and its termination witness. -/
def recovery (g : Fallible σ) (fallback : Generator σ) : Generator (Marked σ) := fun key args h =>
  match h.2 with
  | some msg => mark (fallback key args h.1) (some msg)
  | none => match g key args h.1 with
    | .error msg => mark (fallback key args h.1) (some msg)
    | .ok r => mark r none

theorem tracks (g : Fallible σ) (recover_ : Generator σ) :
    TracksError Prod.fst Prod.snd (build frames (recovery g recover_)) (fallible frames g) := by
  intro leaf args m x val y hit
  cases leaf <;> try { cases hit; exact .local_ }
  case external name =>
    cases loc : frames name
    · simp only [build,poll,loc] at hit
      cases hit
      simp only [fallible,loc]
      exact .local_
    rename_i ps
    rw [bound_call loc] at hit
    simp only [fallible,loc]
    obtain ⟨s,old⟩ := x
    cases old
    · cases go : g name (arguments ps args) s
      all_goals simp only [recovery,go] at hit
      all_goals cases hit; exact ⟨by simp,fun _ => rfl⟩
    · cases hit
      exact ⟨fun _ h => h,by simp⟩

theorem comparison (h : covers frames p) (g : Fallible σ) (fallback : Generator σ) :
    let attempt := build frames (recovery g fallback)
    let real := fallible frames g
    Comparison p names Prod.fst Prod.snd (driver attempt) (driver real) attempt real :=
  ⟨realizes h _,compliant h _,tracks g fallback⟩

end WordService

end ViveProofs.Scheduling.Admission.Dynamic.External
