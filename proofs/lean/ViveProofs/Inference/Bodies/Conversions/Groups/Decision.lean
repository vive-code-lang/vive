-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Setup
import ViveProofs.Inference.Bodies.Output.Emitted

/-! Successful shared elaboration has two source tables.
    Contract eligibility holds on the positions fixed
    before defaults. The final signatures use positions
    fixed by every selected typing. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification LegalHeaders Supplies declarations)
open Setup (Answer Known Installation Computes)
open Checking (Policies)

structure Report (s : Schema) (ws : Array Work) (answer : Answer) (out : Problem) : Prop where
  admissible : valid s ws answer
  policy : Policies s.env ws (before s ws answer)
  positions : Known out = after s ws answer
  names : Output.Named ws out
  empty : out.templateCalls = #[]

variable {ws : Array Work} {ts : Headers.Templates} {env : TypeEnv} {answer : Answer}
variable (prep : prepare ws env ext ts = .ok checker) (ins : Installation checker.problem q) (sel : Known q = answer)
include prep ins sel

theorem solve_source (read_ : Builds q (coding (specification ws env ts)) ws) :
    (∃ rows z, Group.solve ws q = .ok rows z) ↔ valid (specification ws env ts) ws answer := by
  rw [closes read_ (Setup.fresh prep ins),Setup.alternatives prep ins sel,Setup.environment prep ins]
  rfl

theorem stages (src : Source (specification ws env ts) ws answer) (pass : Group.solve ws q = .ok rows out) :
    Report (specification ws env ts) ws answer out := by
  let s := specification ws env ts
  obtain ⟨z,create,close_⟩ := (Group.stages ..).mp pass
  obtain ⟨made,headers⟩ := assessed prep ins sel src create
  have ok := (solve_source prep ins sel made).mp ⟨rows,out,pass⟩
  have input_ := Setup.alternatives prep ins sel
  have ctx := (start prep ins sel src).inputs.captures
  unfold Builds at made
  change ws.mapM infer q = _ at create
  rw [create] at made
  obtain ⟨_,_,made⟩ := made
  have early := raw_positions made ctx
  have late := final_positions made ctx (Setup.fresh prep ins) close_
  rw [input_] at early late
  have raw_ := headers.policies
  rw [early,made.move.env,Setup.environment prep ins] at raw_
  have next := Persistence.solve_keeps.success close_
  have names_ := (headers.grow next).names
  have empty := congrArg Problem.templateCalls (Setup.background prep ins)
  exact ⟨ok,raw_,late,names_,(Output.closed_requests close_).trans (made.move.same.requests.trans empty)⟩

omit prep ins sel

def Produces (ws : Array Work) (env : TypeEnv) (ts : Headers.Templates) (answer : Answer) :=
  ∀ {ext rows out}, Computes ws env ext ts rows out → Report (specification ws env ts) ws answer out

variable (supply : Supplies ws env ts answer) (src : Source (specification ws env ts) ws answer)
include supply src

theorem produces : Produces ws env ts answer := by
  intro _ _ _ run
  obtain ⟨_,_,prepared,loaded,checked⟩ := run
  exact stages prepared (Setup.installation (Headers.prepared prepared).catalog loaded) (Setup.answers supply prepared loaded) src checked

theorem computes_iff (entry : Policies env ws answer) :
    (∃ rows out, Computes ws env ext ts rows out) ↔ LegalHeaders ws env ext ∧ valid (specification ws env ts) ws answer := by
  rw [←Headers.setup_iff ws env ext ts]
  constructor
  · rintro ⟨_,_,c,q,prep,load,run⟩
    exact ⟨⟨c,q,prep,load⟩,(produces supply src ⟨_,_,prep,load,run⟩).admissible⟩
  · rintro ⟨⟨c,q,prep,load⟩,ok⟩
    have ins := Setup.installation (Headers.prepared prep).catalog load
    have sel := Setup.answers supply prep load
    have read_ := built prep ins sel src entry
    obtain ⟨rows,out,run⟩ := (solve_source prep ins sel read_).mpr ok
    exact ⟨rows,out,c,q,prep,load,run⟩

theorem rejected (conflict : Conflict (possible (Setup.Environments (specification ws env ts) answer)
    (script (specification ws env ts) ws)) i j t u) : ¬Computes ws env ext ts rows out :=
  fun run => conflict.impossible (produces supply src run).admissible

end ViveProofs.Inference.Bodies.Conversions.Groups
