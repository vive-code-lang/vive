-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Instances
import ViveProofs.Packages.Resolution.Trace
import ViveProofs.Packages.Resolution.Compatibility

/-! Trace each selected implementation to its source binding, including
    an exact override of a forwarded worker. An invocation with no type
    arguments always keeps its identity in a source-built package. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

inductive Selects : Binding → List Ty → ProcInstance → Prop where
  | tuple : Selects (.tuple ts dest) ts ⟨dest,[]⟩
  | receiver : Selects (.receiver ty dest) (ty::ts) ⟨dest,ts⟩
  | family (arity : args.length = impl.params.length) :
      Selects (.family n impl) (.named n args :: impl.types args) ⟨impl.target,args⟩

/-- Every redirection has an offer on the original invocation. A worker
    specialization has its own exact offer on the forwarded arguments. -/
inductive Route (source : String → Binding → Prop) (r : ProcInstance) : ProcInstance → Prop
  | direct (first : source r.name offer) (select : Selects offer r.types i) : Route source r i
  | through (first : source r.name offer) (select : Selects offer r.types w)
      (exact_ : source w.name (.tuple w.types n)) : Route source r ⟨n,[]⟩

theorem Route.map (h : Route a r i) (move : ∀ n item, a n item → b n item) : Route b r i := by
  cases h with
  | direct first pick => exact .direct (move _ _ first) pick
  | through first pick second => exact .through (move _ _ first) pick (move _ _ second)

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

private theorem through {t : MethodTable}
    (first : ∃ item, Stored (get t r.name) item ∧ Selects item r.types worker)
    (hit : ((MethodChoice.forward worker).enter t.target?).resolve r = .ok i) :
    Route (fun n => Stored (get t n)) r i := by
  obtain ⟨_,offer,pick⟩ := first
  cases next : t.target? worker.name worker.types <;> simp only [MethodChoice.enter,next] at hit
  · cases hit
    exact .direct offer pick
  cases hit
  refine .through offer pick ?_
  unfold MethodTable.target? at next
  unfold get Stored
  cases row : t.lookup worker.name <;> simp [row] at *
  exact next

theorem chosen {t : MethodTable} (hit : t.select r = .ok i) :
    i = r ∨ Route (fun n => Stored (get t n)) r i := by
  dsimp only [MethodTable.select,MethodTable.choice,MethodLookup.choice,MethodTable.direct] at hit
  unfold MethodTable.step ProcedureBindings.choose at hit
  cases row : t.lookup r.name <;> simp only [row] at hit
  · cases hit; exact .inl rfl
  rename_i b
  have current : get t r.name = b := by simp [get,row]
  cases tuple : b.targets.lookup r.types <;> simp only [tuple] at hit
  case some name =>
    cases hit
    exact .inr (.direct (offer := .tuple _ name) (current.symm ▸ tuple) .tuple)
  cases recv : b.receiverTarget? r.types <;> simp only [recv] at hit
  case some name => exact .inr (through (current.symm ▸ choose_receiver recv) hit)
  by_cases default_ : b.hasDefault
  · simp only [default_,if_true] at hit; cases hit; exact .inl rfl
  simp only [default_,if_false] at hit
  cases family : b.familyTarget? r.types <;> simp only [family] at hit
  · cases hit
  rename_i impl
  obtain ⟨name,ts⟩ := impl
  exact .inr (through (current.symm ▸ choose_family family) hit)

theorem requested {p : Checked} (use_ : p.selectMethod r = .ok i) : p.methods.select r = .ok i := by
  obtain ⟨_,chosen,hit⟩ := Result.bind_ok use_
  obtain ⟨_,_,hit⟩ := Result.bind_ok hit
  cases hit; exact chosen

theorem Grounded.selected (base : Grounded inputs units) (hit : link units = .ok graph)
    (picked : graph.selectMethod r = .ok i) :
    i = r ∨ Route (fun n item => ∃ img ∈ units, Trace inputs img n item ∧ Origin inputs n item) r i := by
  rcases chosen (requested picked) with same | route
  · exact .inl same
  right
  refine route.map fun n item read => ?_
  obtain ⟨u,m,path⟩ := (base.linked hit).mp read
  exact ⟨u,m,path,path.origin⟩

def Concrete (p : Checked) := ∀ n i, p.selectMethod ⟨n,[]⟩ = .ok i → i = ⟨n,[]⟩

private theorem none (asked : Selects i [] out) (types : i.HasTypes) : False := by
  cases asked
  exact types rfl

private theorem Route.empty (h : Route a ⟨n,[]⟩ i) (typed : ∀ item, a n item → item.HasTypes) : False := by
  cases h with
  | direct first sel | through first sel _ => exact none sel (typed _ first)

theorem Grounded.concrete (base : Grounded inputs units) (hit : link units = .ok graph) : Concrete graph := by
  intro n i result
  rcases base.selected hit result with same | route
  · exact same
  exact (route.empty fun _ ⟨_,_,_,src⟩ => src.hasTypes).elim

theorem standalone (ok : check p = .ok graph) (hit : graph.selectMethod r = .ok i) :
    i = r ∨ Route (fun n offer => ∃ b key item,
      Provenance p [] b ∧ Derived p b.sourceScope p.bindings key item ∧
      relocate b key = n ∧ item.rename (relocate b) = offer) r i := by
  rcases chosen (requested hit) with same | route
  · exact .inl same
  right
  refine route.map fun key offer read => ?_
  obtain ⟨b,known,same⟩ := checked ok
  have stored : Published b.methods key offer := by
    apply stored_in
    rw [←same]
    cases offer <;> exact lookup_mem read
  obtain ⟨n,o,src | imp,named,eq⟩ := (known.choices .nil).mp stored
  · exact ⟨b,n,o,known,src,named,eq⟩
  · simp [Published] at imp

theorem concrete (ok : check p = .ok graph) : Concrete graph := by
  intro n i hit
  rcases standalone ok hit with same | route
  · exact same
  exfalso
  apply route.empty
  rintro _ ⟨b,_,item,_,⟨_,_,rule⟩,_,rfl⟩
  exact (Binding.renamed_types _ _).mpr rule.hasTypes

theorem Grounded.edge (base : Grounded inputs units) (hit : link units = .ok graph)
    (call : Instances.Edge graph caller target) :
    ∃ req, Instances.Requested graph caller req ∧ Resolves (submitted units) req target ∧ Bounded graph req target ∧
      (target = req ∨ Route (fun n item => ∃ img ∈ units, Trace inputs img n item ∧ Origin inputs n item) req target) := by
  obtain ⟨req,request,answer⟩ := call
  obtain ⟨resolved,bounds⟩ := (select_iff hit).mp answer
  exact ⟨req,request,resolved,bounds,base.selected hit answer⟩

end ViveProofs.Packages.Resolution
