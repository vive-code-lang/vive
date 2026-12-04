-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Frontend

/-! The scalar source criterion selects one table of
    signatures and one list of operand requirements.
    The written header policy and each constant check
    can then be stated on that concrete source typing. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema LegalHeaders)
open Declarations (Typing)
open Checking (Scalars)
open Finalization (plan)

def Joint (s : Schema) (ws : Array Work) (world_ : World) (ds : List Demand) :=
  Setup.Environments s (Setup.Declared s) world_ ∧ Group.Joint s.env none world_ ws.toList ds

def parameter (world_ : World) (a : Headers.Address) (t : Ty) := Setup.position a world_ = some t

structure Principal (s : Schema) (ws : Array Work) (external : Std.HashSet String) (v : World) (ds : List Demand) : Prop where
  legal : LegalHeaders ws s.env external
  unique : ∀ w uses, Joint s ws w uses ↔ w = v ∧ uses = ds
  policies : Checking.Policies s.env ws (parameter v)
  operands : ∀ u ∈ ds, u.permitted s.env
  constants : ∀ w ∈ ws, ∃ r, At s.env none v w r ∧ Finalization.Permitted s.env w r.stored r.chart

theorem typing : Typing s ws w ↔ ∃ ds, Joint s ws w ds := Group.whole_iff.trans exists_and_left.symm

theorem Principal.typed (h : Principal s ws ext v ds) : Typing s ws w ↔ w = v := by simp [typing,h.unique]

private theorem positions (fixed : ∀ w, Typing s ws w ↔ w = v) : Declarations.Required s ws = parameter v := by
  funext i t
  simp [Declarations.required,fixed,parameter]

theorem Principal.accepts (p : Principal s ws ext v ds) : Accepts s ws ext := by
  have actual := (p.unique v ds).mpr ⟨rfl,rfl⟩
  have typed_ := typing.mpr ⟨ds,actual⟩
  have valid : Declarations.Admissible s ws :=
    ⟨ds,⟨⟨v,actual⟩,fun w _ xs in_ body => ⟨rfl,((p.unique w xs).mp ⟨in_,body⟩).2⟩⟩,p.operands⟩
  have pol : Checking.Contracts s ws := by unfold Checking.Contracts; rw [positions (fun _ => p.typed)]; exact p.policies
  refine ⟨⟨p.legal,pol,valid⟩,?_⟩
  intro w hit
  obtain ⟨u,loc,ok⟩ := p.constants w hit
  refine ⟨u,?_,ok⟩
  intro r
  constructor
  · rintro ⟨table_,t,a⟩
    rw [p.typed.mp t] at a
    exact single valid typed_ hit a loc
  · rintro rfl
    exact ⟨v,typed_,loc⟩

theorem principal (h : ResultFor s ws ext out) : ∃ ds, Principal s ws ext (Output.ofEnv out.types) ds := by
  obtain ⟨ds,⟨⟨v,env,body⟩,only⟩,good⟩ := h.accepted.1.2.2
  have actual : Joint s ws v ds := ⟨env,body⟩
  have eq := (h.types.table v).mp (typing.mpr ⟨ds,actual⟩)
  subst v
  have pol : Checking.Policies s.env ws (parameter (Output.ofEnv out.types)) := by
    rw [←positions h.types.table]
    exact h.accepted.1.2.1
  refine ⟨ds,h.accepted.1.1,?_,pol,good,?_⟩
  · intro w us
    exact ⟨fun g => ⟨(h.types.table w).mp (typing.mpr ⟨us,g⟩),(only w () us g.1 g.2).2⟩,
      fun ⟨v,u⟩ => by rw [v,u]; exact actual⟩
  · intro w hit
    obtain ⟨r,sel,ok⟩ := h.accepted.2 w hit
    obtain ⟨v,t,b⟩ := (sel r).mpr rfl
    rw [(h.types.table v).mp t] at b
    exact ⟨r,b,ok⟩

theorem principal_iff (form : Finalization.Profile src env r) (scalar : Scalars env) (views : ViewInputs (workList src) r) (v : World) :
    (∃ out, checkPrepared src env ext pub = .ok out ∧ Output.ofEnv out.types = v) ↔
      ∃ ds, Principal (plan src env) (workList src) ext v ds := by
  constructor
  · rintro ⟨out,ok,rfl⟩
    exact principal (verified form ok)
  · rintro ⟨ds,p⟩
    obtain ⟨out,ok⟩ := (prepare_iff (pub := pub) form scalar views).mpr p.accepts
    exact ⟨out,ok,p.typed.mp (((verified form ok).types.table _).mpr rfl)⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
