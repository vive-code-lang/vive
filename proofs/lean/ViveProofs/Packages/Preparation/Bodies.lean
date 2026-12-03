-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Images
import ViveProofs.Packages.Reselection.Ready
import Vive.Core.Check.ProcedureNames
import Vive.Core.Check.Names

/-! The selected graph is executable at every reachable PC of every
    worker. This includes the bodies added by rechecking key templates
    and the names retained after pruning for multiple roots. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core KeyLower Vive.Compiler.Package
open ViveProofs.Typing.Producer.Images (stages)
open ViveProofs.Typing.Producer.Templates (Library)
open Reselection (Materialized)

private def Agrees (p : Checked) :=
  ∀ a ∈ p.procs, ∀ b ∈ p.procs, a.decl.name = b.decl.name → a.callSites = b.callSites

private theorem hidden (h : Rescoped a b) :
    b.decl.name = a.decl.name ∧ b.callSites = a.callSites := by
  induction h with
  | same => exact ⟨rfl,rfl⟩
  | hide _ ih => exact ih

private theorem pruned (names : (p.procs.map (·.decl.name)).Nodup) (cut : Pruned p g) : Agrees g := by
  intro a m b v key
  obtain ⟨r,x,y⟩ := cut.worker m
  obtain ⟨s,z,w⟩ := cut.worker v
  obtain ⟨l,first⟩ := hidden y
  obtain ⟨t,second⟩ := hidden w
  rw [l,t] at key
  have left := findDecl?_named names x
  have right := findDecl?_named names z
  rw [key,right] at left
  cases Option.some.inj left
  exact first.trans second.symm

private theorem valid (known : Instances.Workers g roots) (same : Agrees g) (q : CheckedProc) (m : q ∈ g.procs) : q.callSites.isOk := by
  obtain ⟨used,run,names⟩ := known
  obtain ⟨i,seen,eq⟩ := List.mem_map.mp (show q.decl.name ∈ used.map (·.name) by
    rw [←names]
    exact List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨r,read,sites⟩ := ((Instances.covers run).resolved _ seen).1
  have proc := Instances.procedure_iff.mpr read
  rw [same q m r (procedure_member proc) (eq.symm.trans (Instances.procedure_name proc).symm)]
  exact (CheckedProc.callSites_ok_iff r).mpr sites

theorem sites {p : Checked} (ran : p.specializeRoots roots = .ok (g,named)) :
    ∀ q ∈ g.procs, q.callSites.isOk := by
  rcases stages ran with empty|⟨_,reuse_⟩|⟨_,_,_,img,_,_,chk,cut⟩
  · simp [empty]
  · intro q m
    have yes := ((sourceGraphWith_results reuse_).2.2.2 q m).2
    unfold CheckedProc.callSites
    unfold CheckedProc.allReachable at yes
    cases s : q.bodyFlow
    · rw [s] at yes; cases yes
    · rfl
  · exact valid (Instances.native ran).workers (pruned (img.recheck_unique chk) cut)

theorem selected {p : Checked} (library : Library) (ran : p.specializeRoots roots = .ok (g,named)) :
    Materialized g :=
  fun q m => ⟨ViveProofs.Typing.Producer.Images.specialized_monomorphic library ran q m,sites ran q m⟩

theorem workers (lib : Library) (b : NativeWorkers.Basis p roots grants pub w g prov) :
    Materialized w.graph := by
  rw [b.renamed]
  exact (selected lib b.selected).renamed _

theorem basis (b : NativeWorkers.Basis p roots grants pub w g prov) :
    Workers.prepare p roots grants pub = .ok w := by
  obtain ⟨foreign,native⟩ := (Exports.authorized_iff _ _).mp b.authorized
  unfold Workers.prepare
  simp only [b.selected,foreign,native,b.decisions,bind,Except.bind,←b.indexed,←b.renamed,←b.lookup]
  rfl

end ViveProofs.Packages.Preparation
