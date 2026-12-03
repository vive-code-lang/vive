-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Features

/-! The native instance traversal has the same discovery order as
    the source traversal, with each source name replaced by its
    canonical object symbol. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (concrete Needed)
open NativeWorkers (Basis)

def issued (w : Workers) (i : ProcInstance) := concrete (w.root i.name)

variable (b : Basis p roots trust archive w g prov) (plain : w.named = []) (mono : Resolution.Concrete p)

include b in
theorem direct (i : ProcInstance) : w.graph.selectMethod i = .ok i := by
  have none_ : w.graph.methods = [] := by rw [b.renamed]; rfl
  simp [Checked.selectMethod,MethodTable.select,Checked.checkMethodBounds,none_,bind,Except.bind,pure,Except.pure]

include b plain in
theorem installed (m : q ∈ g.procs) :
    w.graph.procedure (w.root q.decl.name) = .ok (Rebase.body w.index g q) := by
  have eq := (assignment b plain m).2
  let f := w.index.change
  have find_ : g.procs.find? (fun r => f r.decl.name == w.root q.decl.name) = some q := by
    cases found : g.procs.find? (fun r => f r.decl.name == w.root q.decl.name)
    · have no := List.find?_eq_none.mp found q m
      simp [f,eq] at no
    have h := List.find?_some found
    have equal := (eq_of_beq h).trans eq.symm
    rw [exclusive b plain _ (List.mem_of_find?_eq_some found) _ m equal]
  rw [Instances.procedure_iff,Checked.findProc?_eq,b.renamed,Rebase.bodies,List.find?_map]
  change (g.procs.find? (fun r => f r.decl.name == w.root q.decl.name)).map _ = _
  rw [find_]
  rfl

include b plain in
theorem origin {n : String} (hit : w.graph.findProc? n = some r) :
    ∃ q ∈ g.procs, q.decl.name ∈ w.reads ∧ w.root q.decl.name = n ∧ r = Rebase.body w.index g q := by
  rw [Checked.findProc?_eq] at hit
  have key := List.find?_some hit
  have mem := List.mem_of_find?_eq_some hit
  rw [b.renamed,Rebase.bodies] at mem
  obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
  have need := (original (selected b plain)).mp m
  exact ⟨q,m,(reads_iff b plain).mpr need.1,(assignment b plain m).2.symm.trans (eq_of_beq key),rfl⟩

include b plain in
theorem distinct (ha : Needed p (roots.map concrete) a) (hb : Needed p (roots.map concrete) c)
    (same : issued w a = issued w c) : a = c := by
  obtain ⟨at_,q,hq,_,x⟩ := known (selected b plain) ha
  obtain ⟨bt,r,hr,_,y⟩ := known (selected b plain) hb
  have e : w.root a.name = w.root c.name := congrArg ProcInstance.name same
  rw [←x,←y,←(assignment b plain hq).2,←(assignment b plain hr).2] at e
  have value := exclusive b plain _ hq _ hr e
  cases a; cases c; simp_all

private def site (pair : String × List Ty) := concrete pair.1

include b plain mono in
theorem neighbors (here : Needed p (roots.map concrete) i) :
    ∃ children, Instances.targets p i = .ok children ∧ Instances.targets w.graph (issued w i) = .ok (children.map (issued w)) := by
  obtain ⟨n,ts⟩ := i
  have keep := selected b plain
  obtain ⟨rfl,q,m,found,key⟩ := known keep here
  change q.decl.name = n at key
  subst n
  obtain ⟨_,witness,get_,_,all⟩ := ready keep here
  cases Except.ok.inj (get_.symm.trans found)
  have exists_ : ∃ ss, q.callSites = .ok ss := by
    unfold CheckedProc.callSites
    unfold CheckedProc.allReachable at all
    cases view : q.bodyFlow
    · rw [view] at all; cases all
    · exact ⟨_,rfl⟩
  obtain ⟨ss,sites⟩ := exists_
  have use_ (k : String) (ts : List Ty) (m : (k,ts) ∈ ss) :=
    call keep mono here found ((CheckedProc.callSites_iff sites).mp m)
  have initial : q.calleesAt [] = .ok (ss.map site) := by
    simp only [CheckedProc.calleesAt,sites,bind,Except.bind,pure,Except.pure,Except.ok.injEq,ProcInstance.atSites]
    apply List.map_congr_left
    rintro ⟨k,t⟩ used
    cases (use_ _ _ used).1
    rfl
  have choose : ∀ j ∈ ss.map site, p.selectMethod j = .ok j := by
    intro _ has
    obtain ⟨⟨_,_⟩,u,rfl⟩ := List.mem_map.mp has
    exact (use_ _ _ u).2.1
  refine ⟨_,Instances.direct_targets found initial choose,?_⟩
  refine Instances.direct_targets (installed b plain m) ?_ (fun j _ => direct b j)
  unfold CheckedProc.calleesAt Rebase.body
  rw [Rebase.sites,sites]
  simp only [Except.map,bind,Except.bind,pure,Except.pure,Except.ok.injEq,ProcInstance.atSites,List.map_map]
  apply List.map_congr_left
  rintro ⟨k,t⟩ used
  obtain ⟨rfl,_,via⟩ := use_ k t used
  obtain ⟨_,_,_,eq⟩ := symbol b plain ((reads_iff b plain).mpr (.call here via))
  change concrete (w.index.change k) = concrete (w.root k)
  rw [eq]

include b plain mono in
theorem traversal {selected_ : List String} (sub : selected_ ⊆ w.reads) :
    ∃ order, p.instancesFrom (selected_.map concrete) = .ok order ∧
      w.graph.instancesFrom (selected_.map (concrete ∘ w.root)) = .ok (order.map (issued w)) := by
  have keep := selected b plain
  have full := Instances.specialized keep
  have keys := (Instances.instances_exact full).2
  have roots_ : selected_.map concrete ⊆ Instances.inventory g [] := by
    intro _ h
    obtain ⟨n,m,rfl⟩ := List.mem_map.mp h
    exact (keys _).mpr ((reads_iff b plain).mp (sub m))
  obtain ⟨ys,ran,within⟩ := Instances.reselect full roots_
  refine ⟨ys,ran,?_⟩
  have norm : selected_.map (concrete ∘ w.root) = (selected_.map concrete).map (issued w) := by
    rw [List.map_map]; rfl
  rw [norm]
  refine Instances.rename ran (issued w) ?_ ?_
  · exact fun _ x _ y => distinct b plain ((keys _).mp (within x)) ((keys _).mp (within y))
  · exact fun _ x => neighbors b plain mono ((keys _).mp (within x))

end ViveProofs.Packages.Reselection
