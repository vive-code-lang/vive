-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Plans

/-! Host permission concerns the resolved call graph. A mixed plan
    needs a finite protocol-free region enclosing its present hosts.
    A plan of only host exports counts the whole selected graph. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core Vive.Compiler.Package
open NativeWorkers (Basis)
open Layout (ProtocolFree)

def Visible (w : Workers) (es : List Export) (s : Option Selection) :=
  ∀ e, Plans.Selected es s e → e.name ∈ w.index.concrete

def Admissible (g : Checked) (list : List ProcInstance) :=
  ∀ i ∈ list, ∀ q, g.findProc? i.name = some q → ProtocolFree q

def Area (g : Checked) (roots : List ProcInstance) :=
  ∃ positions, Instances.Covers g roots positions ∧ Admissible g positions

def Region (w : Workers) (es : List Export) :=
  if es.all (·.host) then ∀ q ∈ w.graph.procs, ProtocolFree q else Area w.graph (w.presentHosts es)

def Grant (w : Workers) (es : List Export) (s : Option Selection) := Visible w es s ∧ Region w es

private theorem visible (b : Basis p (rootsFor sel es) grants save w g prov) :
    w.missingHost es (Selection.mask sel) = none ↔ Visible w es sel := by
  cases sel
  · refine ⟨fun _ e m => b.available_root ?_,fun _ => rfl⟩
    exact List.mem_map.mpr ⟨e,m.1,rfl⟩
  · rename_i s
    change w.missingHost es (some (.ofList s.selected)) = none ↔ _
    simp only [Layout.coverage,Std.HashSet.contains_ofList,List.contains_iff_mem,Visible,Plans.Selected,Layout.Requested,and_imp]

theorem cover_iff (g : Checked) (roots : List ProcInstance) :
    Area g roots ↔ ∃ xs, g.instancesFrom roots = .ok xs ∧ Admissible g xs := by
  constructor
  · rintro ⟨a,cover,all⟩
    obtain ⟨xs,plan⟩ := Instances.admits.mpr ⟨a,cover⟩
    exact ⟨xs,plan,fun n m => all _ (cover.needed ((Instances.instances_exact plan).2 n |>.mp m))⟩
  · rintro ⟨xs,ran,all⟩
    exact ⟨xs,Instances.covers ran,all⟩

private theorem empty (g : Checked) : Area g [] :=
  ⟨[],⟨by simp,by simp,by simp⟩,by simp [Admissible]⟩

private theorem extracts (w : Workers) (table : w.byName = w.graph.proceduresByName)
    (pos : w.graph.instancesFrom ns = .ok xs) :
    Capabilities.checkCallable {w.graph with procs := xs.map (fun i => w.byName[i.name]!)} = .ok () ↔ Admissible w.graph xs := by
  have get (i : ProcInstance) (q : CheckedProc) (hit : w.graph.findProc? i.name = some q) : w.byName[i.name]! = q := by
    rw [Std.HashMap.getElem!_eq_get!_getElem?,table,Typing.Contracts.indexed,hit]; rfl
  rw [Layout.callable_iff]
  constructor
  · intro h n m q read
    exact h _ (List.mem_map.mpr ⟨n,m,get _ _ read⟩)
  · intro h r m
    obtain ⟨n,row,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,read,_⟩ := ((Instances.covers pos).resolved _ row).1
    rw [get n q read]
    exact h n row q read

private theorem blank {w : Workers} {es : List Export} (missing : es.any (·.host) = false) : w.presentHosts es = [] := by
  unfold Workers.presentHosts
  exact List.filterMap_eq_nil_iff.mpr fun e m => by simp [List.any_eq_false.mp missing e m]

theorem region {w : Workers} (name : w.byName = w.graph.proceduresByName) :
    w.checkHosts es = .ok () ↔ Region w es := by
  have none_ : w.missingHost es none = none := rfl
  unfold Workers.checkHosts Region
  rw [none_]
  cases h : es.all (·.host)
  · cases h' : es.any (·.host)
    · simp only [h,h',Bool.false_eq_true,if_false,blank h',empty]
      exact iff_true_intro rfl
    · simp only [h,h',Bool.false_eq_true,if_false,if_true,cover_iff]
      cases ran : w.graph.instancesFrom (w.presentHosts es)
      · simp [ran,bind,Except.bind,pure,Except.pure]
      · simpa [ran,bind,Except.bind] using extracts w name ran
  · exact Layout.callable_iff _

theorem grant (b : Basis p (rootsFor sel es) grants save w g prov) :
    w.checkHosts es (Selection.mask sel) = .ok () ↔ Grant w es sel := by
  rw [Layout.checkHosts_iff,visible b,region b.lookup]
  rfl

end ViveProofs.Packages.Preparation
