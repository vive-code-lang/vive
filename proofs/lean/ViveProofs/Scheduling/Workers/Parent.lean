-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Persistence.Result
import ViveProofs.Inference.Persistence.Names
import ViveProofs.Scheduling.Workers.Payload
import ViveProofs.Effects.Authority

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency
open Inference.Persistence (Original BodyResult)
open Effects.Generation (LocalScope)

theorem body_parent (typed : BodyResult env f) (scope_ : LocalScope f) : Parent env f.result := by
  obtain ⟨row,sig,q,z,_,_,shape,types,run⟩ := typed
  obtain ⟨decl,src,task⟩ := scope_
  cases DeclValue.function.inj (shape.symm.trans src)
  rw [←types,←parent_result_iff]
  exact Effects.Generation.generate_parent run task

private theorem installed (env f) : parentResult (Elaboration.installSignature env f) = parentResult env := by
  unfold Elaboration.installSignature
  split <;> with_unfolding_all rfl

private theorem signatures (rows : List CheckedFunction) :
    parentResult (rows.foldl Elaboration.installSignature env) = parentResult env := by
  induction rows generalizing env with
  | nil => rfl
  | cons f fs ih => rw [List.foldl_cons,ih,installed]

private theorem prepared (h : Elaboration.checkPrepared units env ext pub = .ok raw) :
    parentResult raw.types = parentResult env := by
  rw [(Effects.Generation.check_prepared h).2]
  simp only [Elaboration.assemble,←Array.foldl_toList,signatures]

private theorem reported (ok : Vive.Surface.Effects.check raw pub = .ok done_) :
    parentResult done_.types = parentResult raw.types := by
  rw [(Effects.check_success.mp ok).2]
  with_unfolding_all rfl

private theorem annotated (same : Effects.Same m out) : parentResult out.types = parentResult m.types := by
  have view (env) : parentResult (Effects.typeView env) = parentResult env := by with_unfolding_all rfl
  rw [←view out.types,←same.1,view]

/-- An authored procedure with a lexical scope returns a Result
    whose success payload is copyable and whose error domain is 0..0.
    The name condition separates its signature slots from subsequently
    generated numeric instance names. -/
theorem frontend_parent (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions)
    (original : Original f.decl.name.text) (scope_ : LocalScope f) : Parent front.checked.types f.result := by
  obtain ⟨env,raw,_,made,checked,_,same⟩ := Effects.ordinary_frontend ok (Effects.ordinary_of_member ok member)
  obtain ⟨g,mem,view⟩ := ((Effects.admitted_bodies checked).trans same.bodies).symm.member member
  have decl := (Effects.body_fields view).1
  have result : g.result = f.result := by
    have eq := congrArg CheckedFunction.result view
    exact eq
  rw [←parent_result_iff,annotated same,reported checked,prepared made,←result,parent_result_iff]
  exact body_parent (Inference.Persistence.checkPrepared_result made mem (decl.symm ▸ original))
    (by simpa [LocalScope,decl] using scope_)

/-- Every authored non-template task parent in the linked units
    has a returned row with its original declaration and source path. -/
theorem authored_parent (ok : Frontend.admit graph provider opts = .ok front)
    (source : Effects.Generation.Authored front.linked.units w) (original : Original w.decl.name.text)
    (site : Effects.Generation.InBody w.function.body) :
    ∃ f ∈ front.checked.functions, f.path = w.path ∧ f.decl = w.decl ∧ Parent front.checked.types f.result := by
  obtain ⟨f,mem,path,decl⟩ := (Effects.frontend_effects ok).order.authored source
  refine ⟨f,mem,path,decl,frontend_parent ok mem (decl.symm ▸ original) ?_⟩
  exact ⟨w.function,decl ▸ source.function,site⟩

end ViveProofs.Scheduling.Workers
