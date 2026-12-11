-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances
import ViveProofs.Packages.Resolution.Trace
import ViveProofs.Packages.Resolution.Compatibility

/-! A redirect in a source-built package is justified by a scoped
    binding for the exact tuple, nominal receiver, or constructor.
    An invocation with no type arguments always keeps its identity. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

inductive Selects : Binding → List Ty → ProcInstance → Prop where
  | tuple : Selects (.tuple ts dest) ts ⟨dest,[]⟩
  | receiver : Selects (.receiver ty dest) (ty::ts) ⟨dest,ts⟩
  | family (arity : args.length = impl.params.length) :
      Selects (.family n impl) (.named n args :: impl.types args) ⟨impl.target,args⟩

private theorem choose_receiver (h : row.receiverTarget? ts = some name) :
    ∃ i, Stored row i ∧ Selects i ts ⟨name,ts.tail⟩ := by
  unfold ProcedureBindings.receiverTarget? at h
  split at h
  · contradiction
  cases ts with
  | nil => cases h
  | cons ty ts => exact ⟨.receiver ty name,h,.receiver⟩

private theorem choose_family (h : row.familyTarget? ts = some (name,args)) :
    ∃ i, Stored row i ∧ Selects i ts ⟨name,args⟩ := by
  unfold ProcedureBindings.familyTarget? at h
  split at h
  · contradiction
  split at h
  case h_2 => contradiction
  rename_i n ts' ys
  cases read : row.families.lookup n <;> simp only [read,bind,Option.bind] at h
  · contradiction
  rename_i impl
  by_cases valid : (ts'.length == impl.params.length && impl.types ts' == ys)
  case neg => simp [guard,valid] at h
  simp [guard,valid] at h
  obtain ⟨arity,types⟩ : ts'.length = impl.params.length ∧ impl.types ts' = ys := by simpa using valid
  obtain ⟨rfl,rfl⟩ := h
  cases types
  exact ⟨.family n impl,read,.family arity⟩

theorem chosen {t : MethodTable} (hit : t.select r = .ok i) :
    i = r ∨ ∃ item, Stored (get t r.name) item ∧ Selects item r.types i := by
  unfold MethodTable.select MethodTable.choice ProcedureBindings.choose at hit
  cases row : t.lookup r.name <;> simp only [row] at hit
  · cases hit; exact .inl rfl
  rename_i b
  simp only [get,row,Option.getD_some]
  cases tuple : b.targets.lookup r.types <;> simp only [tuple] at hit
  case some name => cases hit; exact .inr ⟨.tuple _ name,tuple,.tuple⟩
  cases recv : b.receiverTarget? r.types <;> simp only [recv] at hit
  case some name => cases hit; exact .inr (choose_receiver recv)
  by_cases default_ : b.hasDefault
  · simp only [default_,if_true] at hit; cases hit; exact .inl rfl
  simp only [default_,if_false] at hit
  cases family : b.familyTarget? r.types <;> simp only [family] at hit
  · cases hit
  rename_i impl
  obtain ⟨name,ts⟩ := impl
  cases hit
  exact .inr (choose_family family)

theorem requested {p : Checked} (use_ : p.selectMethod r = .ok i) : p.methods.select r = .ok i := by
  obtain ⟨_,chosen,hit⟩ := Result.bind_ok use_
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  cases hit; exact chosen

theorem Grounded.selected (base : Grounded inputs units) (hit : link units = .ok graph)
    (picked : graph.selectMethod r = .ok i) :
    i = r ∨ ∃ img ∈ units, ∃ offer,
      Selects offer r.types i ∧ Trace inputs img r.name offer ∧ Origin inputs r.name offer := by
  rcases chosen (requested picked) with same | ⟨offer,read,asked⟩
  · exact .inl same
  obtain ⟨u,m,path⟩ := (base.linked hit).mp read
  exact .inr ⟨u,m,offer,asked,path,path.origin⟩

def Concrete (p : Checked) := ∀ n i, p.selectMethod ⟨n,[]⟩ = .ok i → i = ⟨n,[]⟩

private theorem none (asked : Selects i [] out) (types : i.HasTypes) : False := by
  cases asked
  exact types rfl

theorem Grounded.concrete (base : Grounded inputs units) (hit : link units = .ok graph) : Concrete graph := by
  intro n i result
  rcases base.selected hit result with same | ⟨_,_,_,sel,_,src⟩
  · exact same
  exact (none sel src.hasTypes).elim

theorem standalone (ok : check p = .ok graph) (hit : graph.selectMethod r = .ok i) :
    i = r ∨ ∃ b key item, Provenance p [] b ∧ Derived p b.sourceScope p.bindings key item ∧
      relocate b key = r.name ∧ Selects (item.rename (relocate b)) r.types i := by
  rcases chosen (requested hit) with same | ⟨offer,read,asked⟩
  · exact .inl same
  obtain ⟨b,known,same⟩ := checked ok
  have stored : Published b.methods r.name offer := by
    apply stored_in
    rw [←same]
    cases offer <;> exact lookup_mem read
  obtain ⟨n,o,src | imp,named,eq⟩ := (known.choices .nil).mp stored
  · exact .inr ⟨b,n,o,known,src,named,eq.symm ▸ asked⟩
  · simp [Published] at imp

theorem concrete (ok : check p = .ok graph) : Concrete graph := by
  intro n i hit
  rcases standalone ok hit with same | ⟨b,_,item,_,⟨_,_,rule⟩,_,sel⟩
  · exact same
  exact (none sel ((Binding.renamed_types _ _).mpr rule.hasTypes)).elim

theorem Grounded.edge (base : Grounded inputs units) (hit : link units = .ok graph)
    (call : Instances.Edge graph caller target) :
    ∃ req, Instances.Requested graph caller req ∧ Resolves (submitted units) req target ∧ Bounded graph req target ∧
      (target = req ∨ ∃ img ∈ units, ∃ item, Selects item req.types target ∧ Trace inputs img req.name item) := by
  obtain ⟨req,request,answer⟩ := call
  obtain ⟨resolved,bounds⟩ := (select_iff hit).mp answer
  refine ⟨req,request,resolved,bounds,?_⟩
  rcases base.selected hit answer with same | ⟨u,m,item,rule,path,_⟩
  · exact .inl same
  · exact .inr ⟨u,m,item,rule,path⟩

end ViveProofs.Packages.Resolution
