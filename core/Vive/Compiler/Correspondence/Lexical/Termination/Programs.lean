-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Bodies
import Vive.Compiler.Correspondence.Lexical.SmallStep.Source

/-! A certificate of termination applies to all initial packets, task
    grants, external providers and changing worlds. A responsive
    channel and an input admitting progress yield a finite result. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
open Borrowed (Channel Program Admission Definition Actuals)

def Settled (p : Borrowed.Program) (name : String) :=
  ∀ (admit : Admission) (c : Channel) (xs : Actuals),
    let src := (p.scheduled admit).on c
    Ends (dispatch src) (fun _ => True) (start src name xs)

def Child (p : Borrowed.Program) (d : Definition) (n : String) :=
  ∀ k, d.resolve n = some k → Settled p k

theorem enters (p : Borrowed.Program) (d : Definition) (admit : Admission) (c : Channel) (roots : Roots) :
    Enters (dispatch ((p.scheduled admit).on c)) ⟨d,roots⟩ (Child p d) := by
  intro req covered args s b z hit
  cases req
  case procedure name _ =>
    obtain ⟨k,_,xs,found,_,_,_,rfl,_⟩ := hit
    exact covered name (by simp [names]) k found admit c xs
  all_goals obtain ⟨_,_,rfl⟩ := hit; exact .done True.intro

theorem Settled.absent {p : Borrowed.Program} (absent : p key = none) : Settled p key := by
  intro admit c xs
  have found : ((p.scheduled admit).on c) key = none := absent
  simpa only [start,found] using (Ends.blocked (send := dispatch ((p.scheduled admit).on c)) (Q := fun _ : Option Packet => True))

theorem Settled.intro {p : Borrowed.Program} {d : Definition} (found : p key = some d) (body : Bounded (Child p d) d.decl.body.body) :
    Settled p key := by
  intro admit c xs
  let src := (p.scheduled admit).on c
  have same : src key = some d := found
  change Ends (dispatch src) _ (start src key xs)
  simp only [start,same]
  cases h : d.decl.params.read xs
  · exact .blocked
  · rename_i v
    obtain ⟨args,roots⟩ := v
    exact body.invoke (enters p d admit c roots)

theorem Settled.no_infinite (proof : Settled p key) : ¬Diverges ((p.scheduled admit).on c) key xs m :=
  (proof admit c xs).no_infinite

theorem Settled.finite (proof : Settled p key) (r : Ready ((p.scheduled admit).on c) key xs m) :
    Converges ((p.scheduled admit).on c) key xs m := by
  obtain ⟨v,z,ran,_⟩ := (proof admit c xs).finite r
  exact ⟨v,z,returns_iff.mp ran⟩

end Termination

end Vive.Compiler.Correspondence.Lexical
