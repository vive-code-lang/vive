-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.KeyLower.Defaults
import ViveProofs.Packages.WorkerLookup
import ViveProofs.Packages.Resolution.Winner
import ViveProofs.Typing.Producer.Images

/-! The selected worker search covers each reachable instance request.
    A reused body has no method dispatch at its call sites. Reified
    workers carry their already selected target through the recheck. -/
namespace ViveProofs.Packages.Preparation
open Vive.Core KeyLower Instances

theorem invocation {p : Checked} (workers : Instances.Workers p roots) (found : p.findProc? q.decl.name = some q) (call : q.Invokes n ts) :
    ∃ bs target callee, p.selectMethod (ProcInstance.ofCall n ts bs) = .ok target ∧ p.findProc? target.name = some callee := by
  obtain ⟨used,ran,names⟩ := workers
  have cover := covers ran
  have member : q.decl.name ∈ used.map ProcInstance.name := names ▸ List.mem_map.mpr ⟨q,(findDecl?_member found).1,rfl⟩
  obtain ⟨i,mem,name⟩ := List.mem_map.mp member
  let bs := q.decl.params.zip i.types
  let req := ProcInstance.ofCall n ts bs
  have actual : Requested p i req := ⟨q,name ▸ found,n,ts,call,rfl⟩
  obtain ⟨target,selected⟩ := (cover.resolved i mem).2 req actual
  obtain ⟨d,got,_⟩ := (cover.resolved target (cover.closed i mem target ⟨req,actual,selected⟩)).1
  exact ⟨bs,target,d,selected,got⟩

def Targets (g : Checked) := ∀ q ∈ g.procs, q.LocalBody → ∀ name ts, ProcFlow.Direct q.code name ts →
  g.methods.lookup name = none ∧ (g.findProc? name).isSome

private theorem direct {table : MethodTable} (sel : table.select req = .ok i) (plain : table.lookup req.name = none) : i = req := by
  simpa [MethodTable.select,plain,pure,Except.pure,eq_comm] using sel

private theorem checked_targets (inventory : Workers g roots) (lookup : WorkerLookup.Exact g)
    (plain : ∀ q ∈ g.procs, ∀ {name ts}, ProcFlow.Direct q.code name ts → g.methods.Unbound ∨ g.methods.lookup name = none) :
    Targets g := by
  intro q member impl name ts site
  obtain ⟨bs,chosen,d,selected,callee⟩ := invocation inventory (lookup _ member) (.inl ⟨impl,site⟩)
  have recv := Resolution.requested selected
  have absent := (plain q member site).elim (·.absent recv) id
  rw [direct recv absent] at callee
  exact ⟨absent,Option.isSome_iff_exists.mpr ⟨_,callee⟩⟩

theorem targets {p : Checked} (run : p.specializeRoots roots imageLayout = .ok (g,named)) : Targets g := by
  apply checked_targets (native run).workers (WorkerLookup.specialized run)
  intro q member name ts site
  rcases ViveProofs.Typing.Producer.Images.stages run with empty | ⟨_,reuse⟩ | ⟨root,all,wants,img,checked,built,ok,pruned⟩
  · simp [empty] at member
  · have table : g.methods = p.methods := by rw [(sourceGraphWith_results reuse).1]
    obtain ⟨pc,args,ws,y,n,_,fetch⟩ := site
    right; rw [table]
    exact reusable_call ((sourceGraph_workers reuse).2.2 _ member).2 fetch
  left; rw [pruned.2.2.1]
  exact img.recheck_unbound built ok

theorem lowered_targets (run : lowerKeys p name = .ok graph) : Targets graph := by
  obtain ⟨all,_,run⟩ := Result.bind_ok run
  obtain ⟨_,made,eq⟩ := Result.bind_ok run
  cases eq
  rcases lowerInstances_prune made with ⟨bad,_⟩ | ⟨_,img,base,_,built,ok,_,pruned⟩
  · contradiction
  obtain ⟨roots,workers⟩ := prune_inventory pruned
  apply checked_targets workers (WorkerLookup.pruned pruned)
  intro _ _ _ _ _
  left; rw [(img.prune_workers pruned).2.2.1]
  exact img.recheck_unbound (out:=base) built ok

theorem prepared_targets {p : Checked} (run : p.prepareRoots root = .ok (g,named)) : Targets g := by
  rw [Surface.RootSelection.cached_eq] at run
  exact targets ((Surface.RootSelection.singleton_iff p root).mpr run)

theorem retained_call {p : Checked} (workers : Instances.Workers p roots) (found : p.findProc? q.decl.name = some q)
    (call : q.Invokes n ts) (plain : p.methods.lookup n = none) : ∃ d, p.findProc? n = some d := by
  obtain ⟨bs,chosen,d,sel,hit⟩ := invocation workers found call
  rw [direct (Resolution.requested sel) plain] at hit
  exact ⟨d,hit⟩

theorem selected_root {p : Checked} (run : p.specializeRoots roots imageLayout = .ok (g,named)) (member : n ∈ roots) :
    ∃ q, g.findProc? (workerName named n) = some q := by
  obtain ⟨used,ran,_⟩ := (native run).workers
  have cover := covers ran
  have hit : concrete (workerName named n) ∈ used := cover.roots _ (List.mem_map_of_mem member)
  obtain ⟨proc,found,_⟩ := (cover.resolved _ hit).1
  exact ⟨proc,found⟩

theorem prepared_root {p : Checked} (run : p.prepareRoots root = .ok (g,named)) :
    ∃ q, g.findProc? root = some q := by
  have first := (query run).entry
  have eq : workerName named root = root := Option.some.inj first
  rw [Surface.RootSelection.cached_eq] at run
  have one := (Surface.RootSelection.singleton_iff p root).mpr run
  simpa only [eq] using selected_root one List.mem_cons_self

end ViveProofs.Packages.Preparation
