-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Calls
import ViveProofs.Packages.Symbol

/-! The native graph propagates obligations backwards through calls.
    This is the same set of obligations that traversing source
    instances forwards from one anchor encounters. -/
namespace ViveProofs.Packages.Reselection
open Vive.Core Vive.Compiler.Package
open Instances (concrete Needed)
open NativeWorkers (Basis)
open Dependencies (Inherits)

def Exclusive (g : Checked) (f : String → String) :=
  ∀ q ∈ g.procs, ∀ r ∈ g.procs, f q.decl.name = f r.decl.name → q = r

theorem selected (b : Basis p roots trust archive w g prov) (plain : w.named = []) :
    p.specializeRoots roots .shared = .ok (g,[]) := by rw [←plain]; exact b.selected

theorem schema (b : Basis p ns trusted saved w g prov) (v : w.named = []) :
    w.graph.records = p.records ∧ (p.residentEdits = [] → w.graph.residentEdits = []) := by
  rw [b.renamed]
  have h := (KeyLower.sourceGraphWith_results (search (selected b v))).1
  constructor
  · have eq := congrArg Checked.records h
    exact eq
  · intro none
    rw [WorkerIndex.rename,h]
    simp [none]

theorem assignment (b : Basis p roots trust archive w g prov) (plain : w.named = []) (m : q ∈ g.procs) :
    let n := q.decl.name
    w.root n = workerSymbol p.records q (concrete n) ∧ w.index.change n = w.root n := by
  intro n
  have found := ((original (selected b plain)).mp m).2
  have id_ : NativeWorkers.Identifies w.named n (concrete n) := .inl ⟨plain,rfl⟩
  obtain ⟨owner,read,member⟩ := b.resolve m id_
  cases Option.some.inj (read.symm.trans (Instances.procedure_iff.mp found))
  have root := b.concrete_name member rfl
  exact ⟨root,(b.change member).trans root.symm⟩

theorem exclusive (b : Basis p roots trust archive w g prov) (plain : w.named = []) : Exclusive g w.index.change := by
  intro q m v k same
  obtain ⟨x,a⟩ := assignment b plain m
  obtain ⟨y,c⟩ := assignment b plain k
  rw [a,c,x,y] at same
  have eq := (Symbol.exact_iff.mp same).2.1
  change q.decl.name = v.decl.name at eq
  have read := ((original (selected b plain)).mp m).2
  rw [eq] at read
  exact Except.ok.inj (read.symm.trans ((original (selected b plain)).mp k).2)

def SourceRequires (p : Checked) (start : String) (seed : CheckedProc → Prop) :=
  ∃ k q, Needed p [concrete start] (concrete k) ∧ p.procedure k = .ok q ∧ seed q

def seeds (g : Checked) (f : String → String) (seed : CheckedProc → Prop) (unit : String) :=
  ∃ q ∈ g.procs, f q.decl.name = unit ∧ seed q

def Propagates (g : Checked) (f : String → String) (seed : CheckedProc → Prop) :=
  Inherits (Rebase.Uses f g) (seeds g f seed)

variable {p g : Checked} (keep : p.specializeRoots roots .shared = .ok (g,[])) (mono : Resolution.Concrete p)
    (unique : Exclusive g f)

include keep unique in
private theorem identity (live : Needed p (roots.map concrete) (concrete n))
    (r : CheckedProc) (m : r ∈ g.procs) (same : f n = f r.decl.name) : n = r.decl.name := by
  obtain ⟨_,q,mq,_,name⟩ := known keep live
  change q.decl.name = n at name
  rw [←name] at same ⊢
  rw [unique _ mq _ m same]

include keep mono unique in
private theorem reach (h : Propagates g f seed unit) :
    ∀ n, Needed p (roots.map concrete) (concrete n) → f n = unit → SourceRequires p n seed := by
  unfold Propagates at h
  induction h with
  | own hit =>
    obtain ⟨q,m,rfl,use_⟩ := hit
    intro n live e
    rw [identity keep unique live q m e]
    exact ⟨_,_,.root List.mem_cons_self,((original keep).mp m).2,use_⟩
  | call via _ ih =>
    obtain ⟨_,dst,rfl,rfl,uses⟩ := via
    obtain ⟨q,m,rfl,_,ts,site⟩ := uses
    intro n live e
    cases identity keep unique live q m e
    have to_ := (call keep mono live ((original keep).mp m).2 site).2.2
    obtain ⟨k,r,steps,found,needs⟩ := ih dst (.call live to_) rfl
    exact ⟨k,r,(Needed.call (Needed.root List.mem_cons_self) to_).then_ steps,found,needs⟩

include keep mono in
private theorem inherit (here : Needed p (roots.map concrete) (concrete n)) (path : Needed p [concrete n] i)
    (req : Propagates g f seed (f i.name)) : Propagates g f seed (f n) := by
  induction path with
  | root hit => cases List.mem_singleton.mp hit; exact req
  | @call i target path step ih =>
    have keep_ := here.then_ path
    have k : i = concrete i.name := by
      have ts := (ready keep keep_).1
      cases i; cases ts; rfl
    rw [k] at keep_ step
    have used := ((edge keep mono keep_).mp step).2
    exact ih (.call ⟨i.name,_,rfl,rfl,used⟩ req)

include keep mono unique in
theorem propagates (here : Needed p (roots.map concrete) (concrete n)) :
    Propagates g f seed (f n) ↔ SourceRequires p n seed := by
  constructor
  · exact fun h => reach keep mono unique h n here rfl
  · rintro ⟨k,q,path,lookup,req⟩
    have member := here.then_ path
    have key := Instances.procedure_name lookup
    cases key
    exact inherit keep mono here path (.own ⟨_,(original keep).mpr ⟨member,lookup⟩,rfl,req⟩)

end ViveProofs.Packages.Reselection
