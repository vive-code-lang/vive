-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Frontend

/-! The full source criterion requires a unique
    signature table and demand list after selecting
    defaults, the early header policy on raw worlds,
    and permitted constants in every lexical report. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema LegalHeaders)
open Checking (Scalars)
open Finalization (plan)

def Joint (s : Schema) (ws : Array Work) (w : World) (ds : List Demand) :=
  incoming s w ∧ resolved (incoming s) (Groups.script s ws) w () ds

structure Principal (s : Schema) (ws : Array Work) (external : Std.HashSet String) (v : World) (ds : List Demand) : Prop where
  legal : LegalHeaders ws s.env external
  unique : ∀ w uses, Joint s ws w uses ↔ w = v ∧ uses = ds
  policies : Checking.Policies s.env ws (DiscoveryRules.early s ws)
  operands : ∀ u ∈ ds, u.permitted s.env
  constants : ∀ w ∈ ws, ∃ r, At s ws v w r ∧ Finalization.Permitted s.env w r.stored r.chart

theorem typed_iff : typing s ws w ↔ ∃ ds, Joint s ws w ds := exists_and_left.symm

theorem Principal.typed (h : Principal s ws ext v ds) : typing s ws w ↔ w = v := by simp [typed_iff,h.unique]

theorem Principal.accepts (p : Principal s ws ext v ds) : Accepts s ws ext := by
  have actual := (p.unique v ds).mpr ⟨rfl,rfl⟩
  have typed_ := typed_iff.mpr ⟨ds,actual⟩
  have valid : Groups.valid s ws (Setup.Declared s) :=
    ⟨ds,⟨⟨v,actual⟩,fun w _ xs in_ body => ⟨rfl,((p.unique w xs).mp ⟨in_,body⟩).2⟩⟩,p.operands⟩
  refine ⟨⟨p.legal,p.policies,valid⟩,?_⟩
  intro w hit
  obtain ⟨u,loc,ok⟩ := p.constants w hit
  refine ⟨u,?_,ok⟩
  intro r
  constructor
  · rintro ⟨table_,t,a⟩
    change At s ws table_ w r at a
    rw [p.typed.mp t] at a
    exact agreement valid typed_ hit a loc
  · rintro rfl
    exact ⟨v,typed_,loc⟩

theorem principal (h : ResultFor s ws ext out) : ∃ ds, Principal s ws ext (Output.ofEnv out.types) ds := by
  obtain ⟨ds,⟨⟨v,env,body⟩,only⟩,good⟩ := h.accepted.1.2.2
  have actual : Joint s ws v ds := ⟨env,body⟩
  have eq := (h.types.table v).mp (typed_iff.mpr ⟨ds,actual⟩)
  subst v
  refine ⟨ds,h.accepted.1.1,?_,h.accepted.1.2.1,good,?_⟩
  · intro w us
    exact ⟨fun g => ⟨(h.types.table w).mp (typed_iff.mpr ⟨us,g⟩),(only w () us g.1 g.2).2⟩,
      fun ⟨v,u⟩ => by rw [v,u]; exact actual⟩
  · intro w hit
    obtain ⟨r,sel,ok⟩ := h.accepted.2 w hit
    obtain ⟨v,t,b⟩ := (sel r).mpr rfl
    rw [(h.types.table v).mp t] at b
    exact ⟨r,b,ok⟩

theorem principal_iff (form : Profile src env) (scalar : Scalars env) (views : Replacements.AnnotatedViews (workList src)) (v : World) :
    (∃ out, checkPrepared src env ext pub = .ok out ∧ Output.ofEnv out.types = v) ↔
      ∃ ds, Principal (plan src env) (workList src) ext v ds := by
  constructor
  · rintro ⟨out,ok,rfl⟩
    exact principal (verified form ok)
  · rintro ⟨ds,p⟩
    obtain ⟨out,ok⟩ := (prepare_iff (pub := pub) form scalar views).mpr p.accepts
    exact ⟨out,ok,p.typed.mp (((verified form ok).types.table _).mpr rfl)⟩

end ViveProofs.Inference.Bodies.Conversions.Annotations
