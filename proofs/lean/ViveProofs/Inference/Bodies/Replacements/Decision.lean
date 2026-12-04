-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Policy
import ViveProofs.Inference.Bodies.Checking.Decision

/-! The deferred worklist supplies the contracts needed
    for shared inference when omitted private annotations
    require scalar types. A successful run computes all
    and only the common positions of the source typings. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification declarations LegalHeaders)
open Setup (Known Computes)
open Checking (Accepts Plain Scalars Contracts)
open Declarations (Admissible)

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates}
variable (src : Plain (specification work env ts) work r) (copy : Scalars env) (views : AnnotatedViews work)
include src copy views

theorem complete (typed : Accepts (specification work env ts) work ext) :
    ∃ rows out, Computes work env ext ts rows out ∧ Known out = Declarations.Required (specification work env ts) work := by
  obtain ⟨legal,policy,valid⟩ := typed
  obtain ⟨c,z,prep,load⟩ := (Headers.setup_iff work env ext ts).mpr legal
  have ins := Setup.installation (Headers.prepared prep).catalog load
  have basis := conservative prep src load
  have p := profile prep src load copy views valid.compatible policy
  have solvable : Group.Solvable z work := by rw [Setup.criterion prep ins rfl,basis.decision]; exact valid
  obtain ⟨rows,out,run⟩ := (Group.solve_iff (Setup.profile prep ins rfl p) (Setup.fresh prep ins)).mpr solvable
  have ok : Computes work env ext ts rows out := ⟨c,z,prep,load,run⟩
  exact ⟨rows,out,ok,Checking.position src ok⟩

theorem decision : (∃ rows out, Computes work env ext ts rows out) ↔ Accepts (specification work env ts) work ext := by
  refine ⟨fun ⟨_,_,run⟩ => Checking.sound src run,?_⟩
  intro ok
  obtain ⟨rows,out,run,_⟩ := complete src copy views ok
  exact ⟨rows,out,run⟩

end ViveProofs.Inference.Bodies.Replacements
