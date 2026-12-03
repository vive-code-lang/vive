-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Faults
import Vive.Core.Check.Growth

/-! Requirements are checked on the prepared safety graph. It keeps the
    same record declarations when concrete method instances add bodies. -/
namespace Vive.Core

theorem AdmissionInstances.records {q : Checked} (run : prepare p inst src = .ok (q,visits,rows)) :
    q.records = p.records := by
  unfold prepare at run
  dsimp only at run
  split at run
  · cases Except.ok.inj run; rfl
  simp only [pure_bind] at run
  obtain ⟨xs,_,out⟩ := Result.bind_ok run
  cases e : xs.unzip
  rw [e] at out
  cases Except.ok.inj out
  rfl

namespace Admission

def specializes (p : Checked) := p.methods.preparesInstances || p.needsLogicalInstances

def Safety (unit : Prepared) (safety : Checked) (visits : List ProcInstance) :=
  let p := unit.checked
  ∃ instances, p.methodInstances p.needsLogicalInstances = .ok instances ∧
    if specializes p then ∃ sources, AdmissionInstances.prepare p instances unit.sources = .ok (safety,visits,sources)
    else safety = p ∧ visits = instances

theorem Safety.records (h : Safety unit safety visits) : safety.records = unit.checked.records := by
  obtain ⟨_,_,src⟩ := h
  split at src
  · obtain ⟨_,made⟩ := src
    exact AdmissionInstances.records made
  · rw [src.1]

theorem Safety.plain (h : Safety unit safety visits) (off : specializes unit.checked = false) : safety = unit.checked := by
  obtain ⟨_,_,src⟩ := h
  simp [off] at src
  exact src.1

def Ordinary (p : Checked) := p.methods = [] ∧ p.needsLogicalInstances = false

theorem Safety.ordinary (h : Safety unit s visits) (ordinary : Ordinary unit.checked) :
    s = unit.checked ∧ visits = [] := by
  obtain ⟨names,hit,src⟩ := h
  have off : specializes unit.checked = false := by simp only [specializes,ordinary.1,ordinary.2]; rfl
  simp only [off,Bool.false_eq_true,if_false] at src
  simp only [Checked.methodInstances,ordinary.1,ordinary.2,List.isEmpty_nil,Bool.not_false,Bool.true_and,if_true] at hit
  exact ⟨src.1,src.2.trans (Except.ok.inj hit).symm⟩

theorem checked_inference (ok : checkBindings p mode finish imports memo excludes = .ok result)
    (chosen : prepareBindings p mode imports memo excludes = .ok unit) :
    ∃ safety visits table, Safety unit safety visits ∧
      Requirements.infer safety visits imports.requirements = .ok table ∧
      finish unit.sourceScope unit.sourceMethods unit.checked (fun _ => unit.project table) unit.rows unit.slices = result := by
  obtain ⟨_,prepared,run⟩ := Result.bind_ok ok
  cases Except.ok.inj (prepared.symm.trans chosen)
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  let final := fun (safety : Checked) (visits : List ProcInstance) => do
    let requirements ← Requirements.infer safety visits imports.requirements
    checkTables unit.checked
    Capabilities.check unit.checked
    return finish unit.sourceScope unit.sourceMethods unit.checked (fun _ => unit.project requirements) unit.rows unit.slices
  have close safety visits (got : final safety visits = .ok result) :
      ∃ table, Requirements.infer safety visits imports.requirements = .ok table ∧
        finish unit.sourceScope unit.sourceMethods unit.checked (fun _ => unit.project table) unit.rows unit.slices = result := by
    obtain ⟨table,hit,go⟩ := Result.bind_ok got
    obtain ⟨_,_,go⟩ := Result.bind_ok go
    obtain ⟨_,_,eq⟩ := Result.bind_ok go
    exact ⟨table,hit,Except.ok.inj eq⟩
  by_cases active : unit.checked.methods.preparesInstances || unit.checked.needsLogicalInstances
  · simp only [active,if_true,pure_bind] at run
    obtain ⟨xs,methods,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨⟨safety,visits,sources⟩,here,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨_,_,run⟩ := Result.bind_ok run
    obtain ⟨table,infer_,last⟩ := close safety visits run
    exact ⟨_,_,table,⟨xs,methods,by simp only [specializes,active,if_true]; exact ⟨_,here⟩⟩,infer_,last⟩
  simp only [active,if_false,pure_bind] at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨xs,methods,run⟩ := Result.bind_ok run
  obtain ⟨table,infer_,last⟩ := close unit.checked xs run
  exact ⟨unit.checked,xs,table,⟨xs,methods,by simp [specializes,active]⟩,infer_,last⟩

def Authorized (p : Checked) (visits : List ProcInstance) (seed : List Requirements.Fact) :=
  ∃ table, Requirements.infer p visits seed = .ok table ∧
    (Requirements.needsInference p → ∃ r : Requirements.Inference p visits seed table,
      Typing.Contracts.Authorizes p.records r.duties)

theorem authorized (ok : checkBindings p mode finish imports memo excludes = .ok result)
    (chosen : prepareBindings p mode imports memo excludes = .ok unit) :
    ∃ safety visits, Safety unit safety visits ∧ Authorized safety visits imports.requirements := by
  obtain ⟨safety,visits,table,stage,done,_⟩ := checked_inference ok chosen
  refine ⟨safety,visits,stage,table,done,fun trigger => ?_⟩
  obtain ⟨r⟩ := (Requirements.inference_iff trigger).mp done
  exact ⟨r,r.authorized (by rw [stage.records]; exact prepared_nominals chosen)⟩

end Admission

theorem check_requirements (ok : check source = .ok p) :
    ∃ unit safety visits, unit.checked = p ∧ Admission.Safety unit safety visits ∧
      Admission.Authorized safety visits [] := by
  obtain ⟨unit,read_,eq⟩ := check_prepared ok
  unfold check withChecked withCheckedBindings at ok
  obtain ⟨s,v,h,a⟩ := Admission.authorized ok read_
  exact ⟨unit,s,v,eq,h,a⟩

theorem KeyLower.ConcreteImage.recheck_requirements {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p) :
    ∃ unit safety visits, unit.checked = p ∧ Admission.Safety unit safety visits ∧
      Admission.Authorized safety visits [] := by
  obtain ⟨unit,read_,eq⟩ := img.recheck_prepared ok
  obtain ⟨s,v,h,a⟩ := Admission.authorized ok read_
  exact ⟨unit,s,v,eq,h,a⟩

theorem check_authorized (ok : check source = .ok p) (off : Admission.specializes p = false)
    (trigger : Requirements.needsInference p) :
    ∃ visits table, ∃ r : Requirements.Inference p visits [] table, Typing.Contracts.Authorizes p.records r.duties := by
  obtain ⟨unit,s,v,rfl,stage,accepted⟩ := check_requirements ok
  cases stage.plain off
  obtain ⟨table,_,proof⟩ := accepted
  exact ⟨v,table,proof trigger⟩

theorem check_inference (ok : check source = .ok p) (plain : Admission.Ordinary p) (active : Requirements.needsInference p) :
    ∃ table, Nonempty (Requirements.Inference p [] [] table) := by
  obtain ⟨u,s,v,rfl,h,a⟩ := check_requirements ok
  obtain ⟨rfl,rfl⟩ := h.ordinary plain
  obtain ⟨t,read_,_⟩ := a
  exact ⟨t,(Requirements.inference_iff active).mp read_⟩

theorem KeyLower.ConcreteImage.recheck_inference {img : KeyLower.ConcreteImage} (ok : img.recheck = .ok p)
    (plain : Admission.Ordinary p) (active : Requirements.needsInference p) :
    ∃ table, Nonempty (Requirements.Inference p [] [] table) := by
  obtain ⟨u,s,v,rfl,h,a⟩ := img.recheck_requirements ok
  obtain ⟨rfl,rfl⟩ := h.ordinary plain
  obtain ⟨t,read_,_⟩ := a
  exact ⟨t,(Requirements.inference_iff active).mp read_⟩

end Vive.Core
