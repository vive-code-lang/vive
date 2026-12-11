-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Origins
import ViveProofs.Inference.Templates.Exports
import ViveProofs.Effects.Pipeline

/-! The completed Surface pipeline retains the elaborator's whole
    instance report, including positions, typed signatures, source
    substitutions and request metadata. Effects and ownership
    annotate the same functions in order. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Effects (bodyView SameBodies)

theorem Worker.owner (w : Worker env (schemes env units) log k n f) :
    (metadata (schemes env units) log k).declaration = k.1 := stored_key w.found

theorem Worker.transfer (w : Worker env ts log k n f) (same : bodyView f = bodyView g) :
    Worker env ts log k n g := by
  have copy : Worker env ts log k n (bodyView f) := ⟨w.found,w.numeric,w.path,w.instance_,w.types,w.origin,w.used⟩
  rw [same] at copy
  exact ⟨copy.found,copy.numeric,copy.path,copy.instance_,copy.types,copy.origin,copy.used⟩

private theorem observed {i : Nat} (views : SameBodies raw out) (at_ : raw.functions[i]? = some f) :
    ∃ g, out.functions[i]? = some g ∧ bodyView f = bodyView g := by
  have eq := congrArg (fun fs : Array CheckedFunction => fs[i]?) views
  simp only [Array.getElem?_map,at_,Option.map_some] at eq
  obtain ⟨g,mem,same⟩ := Option.map_eq_some.mp eq.symm
  exact ⟨g,mem,same.symm⟩

theorem Published.transfer {raw out : CheckedModule}
    (p : Published env base ts log ns raw.functions) (eq : SameBodies raw out) :
    Published env base ts log ns out.functions := by
  have size := congrArg Array.size eq
  simp only [Array.size_map] at size
  refine ⟨p.numbered,size.symm.trans p.count,p.issued,?_⟩
  intro k n hit
  obtain ⟨f,index,w⟩ := p.worker k n hit
  obtain ⟨g,at_,view⟩ := observed eq index
  exact ⟨g,at_,w.transfer view⟩

theorem Results.transfer (h : Results units env ext pub raw) (same : SameBodies raw out) :
    Results units env ext pub out := by
  obtain ⟨checker,s,q,log,ts,prep,report⟩ := h
  refine ⟨checker,s,q,log,ts,prep,report.expansion,report.environment,report.complete,report.demands,
    ?_,report.published.transfer same⟩
  intro g mem
  obtain ⟨f,old,eq⟩ := same.symm.member mem
  change (bodyView g).templateOrigin = s.origins[(bodyView g).decl.name.text]?
  rw [←eq]
  exact report.origins f old

theorem admitted_instances (pass : Effects.Admits units ext pub out) : ∃ env, Results units env ext pub out := by
  obtain ⟨env,raw,checked,typed,effects,_,eq⟩ := pass
  exact ⟨env,(checkPrepared_instances typed).transfer ((Effects.admitted_bodies effects).trans eq.bodies)⟩

theorem checkUnits_instances (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok p) :
    ∃ env, Results units env ext pub p.checked := admitted_instances (Effects.pipeline ok)

end ViveProofs.Inference.Templates
