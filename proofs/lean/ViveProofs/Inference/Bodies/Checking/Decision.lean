-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Models

/-! An ordinary group passes shared inference exactly when its
    headers are legal, the required positions satisfy the
    contract policies, and its joint typing has a unique
    permitted list of operand requirements. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification LegalHeaders)
open Setup (Computes Known)
open Declarations (Required Admissible)
variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates}

def Accepts (s : Headers.Schema) (work : Array Work) (ext : Std.HashSet String) :=
  LegalHeaders work s.env ext ∧ Contracts s work ∧ Declarations.Admissible s work

theorem sound (src : Plain (specification work env ts) work r) (run : Computes work env ext ts rows out) :
    Accepts (specification work env ts) work ext := by
  have seen := produced src run
  obtain ⟨c,_,prep,_⟩ := run
  exact ⟨(Headers.prepare_iff work env ext ts).mp ⟨c,prep⟩,seen.policy,seen.evidence.valid⟩

theorem ready (src : Plain (specification work env ts) work) (scalar : Scalars env)
    (checked : Accepts (specification work env ts) work ext) : Declarations.Ready (specification work env ts) work := by
  obtain ⟨legal,policy,joint⟩ := checked
  exact start_profile src legal joint.compatible (policy.proposed src.program scalar joint.compatible)

theorem complete (src : Plain (specification work env ts) work) (scalar : Scalars env)
    (typed : Accepts (specification work env ts) work ext) :
    ∃ rows out, Computes work env ext ts rows out ∧ Known out = Declarations.Required (specification work env ts) work :=
  Declarations.complete src.program (ready src scalar typed) typed.1 typed.2.2

theorem decision (src : Plain (specification work env ts) work) (scalar : Scalars env) :
    (∃ rows out, Computes work env ext ts rows out) ↔ Accepts (specification work env ts) work ext := by
  refine ⟨fun ⟨_,_,run⟩ => sound src run,?_⟩
  intro ok
  obtain ⟨rows,out,run,_⟩ := complete src scalar ok
  exact ⟨rows,out,run⟩

theorem order {other : Array Work} (src : Plain (specification work env ts) work) (scalar : Scalars env)
    (perm : work.toList.Perm other.toList) (ok : Computes work env ext ts rows z) :
    ∃ entries y, Computes other env ext ts entries y ∧ Headers.readPosition z = Headers.readPosition y := by
  have typed := sound src ok
  have ready_ := ready src scalar typed
  have compatible_ := typed.2.2.compatible
  have r := Declarations.recognizes src.program compatible_
  have mem : ∀ a, a ∈ work ↔ a ∈ other := fun _ => Array.mem_toList.symm.trans (perm.mem_iff.trans Array.mem_toList)
  have unique := src.1.distinct.unique
  have next := (Headers.recognized_same unique mem).mp r
  have second : Headers.Supplies other env ts (Declarations.Proposal (specification work env ts) work) := by
    rw [←Declarations.proposed src.program compatible_]
    intro _ _ _ prep read addr ty
    rw [Headers.answers_same unique mem]
    exact next.supplies prep read addr ty
  exact Setup.order (Declarations.supplies src.program compatible_) second ready_ perm ok

end ViveProofs.Inference.Bodies.Checking
