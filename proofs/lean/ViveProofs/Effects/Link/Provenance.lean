-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Identity

/-! Every final annotation comes from a declaration in the input
    graph. Forward materialization selects a terminal annotation;
    numeric substitution retains the scheme's annotation. -/
namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Generation (work_iff)
open Inference.Templates (checkPrepared_instances checkPrepared_authored)

private theorem collected_bound (ok : Collect g pre) (unit : m ∈ pre.linked.units) (mem : d ∈ m.2.declarations)
    (val : d.value = .function fn) : ∃ key, Forward.Original g key fn := by
  obtain ⟨u,owner,e,member,_,_,rename⟩ := ok.source unit mem
  unfold Symbols.rename at rename
  dsimp only at rename
  split at rename
  · obtain ⟨src,shape,bound⟩ := Forward.renamed_annotation rename val
    exact ⟨_,u,owner,e,member,src,shape,rfl,bound⟩
  · cases Except.ok.inj rename
    exact ⟨_,u,owner,_,member,fn,val,rfl,rfl⟩

private theorem inherited (src : Forward.Original g n f) (eq : fn.effects = f.effects) : Forward.Original g n fn := by
  obtain ⟨u,h,d,m,t,s,k,e⟩ := src
  exact ⟨u,h,d,m,t,s,k,eq.trans e⟩

theorem linked_bound (run : linkGraph g host = .ok out) (unit : m ∈ out.units) (mem : d ∈ m.2.declarations)
    (val : d.value = .function fn) : ∃ key, Forward.Original g key fn := by
  cases h : (Names.collect g).qualifiedTypes with
  | false =>
    obtain ⟨_,read,rfl⟩ := unqualified run h
    exact collected_bound read unit mem val
  | true =>
    obtain ⟨pre,state,first,_,rfl,source⟩ := Forward.linked run h
    unfold materialize at unit
    dsimp only at unit
    obtain ⟨⟨path,original⟩,here,rfl⟩ := Array.mem_map.mp unit
    dsimp only at mem
    obtain ⟨d,hit,rfl⟩ := Array.mem_map.mp mem
    cases eq : state.resolved[d.name.text]? with
    | none => exact collected_bound first here hit ((unreplaced eq).symm.trans val)
    | some f =>
      cases DeclValue.function.inj ((Forward.replaces eq).symm.trans val)
      obtain ⟨k,_,_,_,_,copy,src⟩ := source _ _ eq
      exact ⟨k,inherited src copy.2⟩

private theorem specialized (h : Inference.Templates.Instance t arg name out) (val : out.value = .function fn) :
    ∃ src, t.decl.value = .function src ∧ fn.effects = src.effects := by
  obtain ⟨src,_,shape,_,_,_,_,_,_,_,rfl⟩ := h
  cases DeclValue.function.inj val
  exact ⟨src,shape,rfl⟩

/-- Each checked bound is copied from a linked declaration,
    including a template when the checked row is an instance. -/
theorem prepared_bound (ok : Elaboration.checkPrepared units env ext pub = .ok out)
    (mem : row ∈ out.functions) (val : row.decl.value = .function fn) :
    ∃ u ∈ units, ∃ d ∈ u.2.declarations, ∃ src, d.value = .function src ∧ fn.effects = src.effects := by
  obtain ⟨i,slot⟩ := Array.mem_iff_getElem?.mp mem
  by_cases lo : i < (Elaboration.workList units).size
  · have present : ∃ w, (Elaboration.workList units)[i]? = some w := ⟨_,Array.getElem?_eq_getElem lo⟩
    obtain ⟨w,hit⟩ := present
    obtain ⟨f,at_,_,decl⟩ := checkPrepared_authored ok hit
    cases Option.some.inj (slot.symm.trans at_)
    obtain ⟨u,one,d,seen,_,_,_,rfl⟩ := (work_iff units w).mp (Array.mem_of_getElem? hit)
    rw [decl] at val
    exact ⟨u,one,d,seen,fn,val,rfl⟩
  · obtain ⟨_,_,_,_,ts,_,result⟩ := checkPrepared_instances ok
    obtain ⟨_,_,_,_,worker⟩ := result.published.position (by omega) slot
    obtain ⟨src,shape,eff⟩ := specialized worker.instance_.1 val
    obtain ⟨u,one,d,seen,_,_,_,_,_,same⟩ := Inference.Templates.collected ts worker.found
    rw [same] at shape
    exact ⟨u,one,d,seen,src,shape,eff⟩

/-- The declaration bound of every returned function is an original
    token array or an omitted bound of a generated projection getter. -/
theorem frontend_annotation (ok : Frontend.admit graph provider opts = .ok front)
    (mem : row ∈ front.checked.functions) (val : row.decl.value = .function fn) :
    ∃ leaf, Annotation graph leaf fn.effects := by
  obtain ⟨expanded,link,source,run,_,_,_,_,_,prepared,effects,_,same⟩ := prepared_units ok (ordinary_of_member ok mem)
  have pair := (admitted_bodies effects).trans same.bodies
  obtain ⟨r,hit,id⟩ := pair.symm.member mem
  have shape : r.decl.value = .function fn := by rw [(body_fields id).1,val]
  obtain ⟨u,one,d,seen,src,shape,eff⟩ := prepared_bound prepared hit shape
  obtain ⟨leaf,ref⟩ := linked_bound run one seen shape
  exact ⟨leaf,eff.symm ▸ original source ref⟩

theorem restored_mask (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (mem : row ∈ front.checked.functions) (val : row.decl.value = .function fn) : Mask (mask fn.effects) := by
  obtain ⟨_,origin⟩ := frontend_annotation ok mem val
  exact origin.form (restored_graph_names load)

end ViveProofs.Effects.Link
