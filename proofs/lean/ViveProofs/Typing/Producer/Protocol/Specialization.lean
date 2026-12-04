-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Issuer
import ViveProofs.Packages.Preparation.Calls
import ViveProofs.Packages.Preparation.Bodies

/-! Grant receipts for the worker graph returned by source reuse or concrete image construction and pruning. -/
namespace ViveProofs.Typing.Producer.Protocol

open Vive.Core

open KeyLower
open Packages.Preparation (Targets)

private theorem live (targets : Targets p) (mem : q ∈ p.procs) (body_ : 0 < q.code.size → q.LocalBody) : LiveCalls p q := by
  intro pc n ts args ws y z visited at_
  have hi := (Array.getElem?_eq_some_iff.mp at_).1
  exact (targets q mem (body_ (by omega)) n ts ⟨pc,args,ws,y,z,visited,at_⟩).2

theorem reused (src : Issuer p) (reuse_ : sourceGraph? p all = .ok (some g))
    (targets : Targets g) : Receipt g := by
  have old := (sourceGraph_workers reuse_).2.2
  have paid : Funding p g := by
    intro q mem
    obtain ⟨prev,ready⟩ := old q mem
    have stable : Stable p q := src.stable prev (fun hit => Or.inl (reusable_call ready hit))
    exact ⟨q,findDecl?_named src.unique prev,.same,fun _ => src.valid prev (src.gates _ prev stable)⟩
  exact paid.receipt src.check (by rw [(sourceGraphWith_results reuse_).1]) (fun q m => src.sites (old q m).1)
    (fun q m => live targets m (src.local_ (old q m).1))

private theorem local_copy (h : Rescoped a q) (impl : a.LocalBody) : q.LocalBody := by
  induction h <;> assumption

theorem pruned (src : Issuer p) (safe : ∀ q ∈ p.procs, Gates q)
    (cut : Pruned p g) (sites : ∀ q ∈ g.procs, q.callSites.isOk) (targets : Targets g) : Receipt g := by
  have paid : Funding p g := by
    intro q mem
    obtain ⟨a,old,sh⟩ := cut.worker mem
    have name := congrArg (fun q : CheckedProc => q.decl.name) sh.unhide
    change q.decl.name = a.decl.name at name
    rw [name]
    exact ⟨a,findDecl?_named src.unique old,sh,fun _ => src.valid old (safe a old)⟩
  apply paid.receipt src.check cut.2.2.1 sites
  intro q mem
  obtain ⟨a,old,sh⟩ := cut.worker mem
  apply live targets mem
  have code : q.code = a.code := congrArg SSA.Graph.frame sh.body.2
  rw [code]
  exact fun ok => local_copy sh (src.local_ old ok)

theorem specialized (src : Issuer p) (run : p.specializeRoots roots = .ok (g,labels)) : Receipt g := by
  have calls := Packages.Preparation.targets run
  have sites := Packages.Preparation.sites run
  rcases Images.stages run with empty|⟨_,kept⟩|⟨_,_,_,img,out,built,read_,cut⟩
  · obtain ⟨ns,read_⟩ := names sites
    exact ⟨ns,read_,by simp [Granted,empty]⟩
  · exact reused src kept calls
  have before := Issuer.rechecked read_
  exact pruned before (fun _ mem => before.unboundGates (img.recheck_unbound built read_) mem) cut sites calls

theorem source (admit : Vive.Core.check input = .ok p)
    (run : p.specializeRoots roots = .ok (g,labels)) : Receipt g :=
  specialized (.admitted admit) run

theorem fromFiles (ok : Vive.Compiler.fromFiles files cfg = .ok p)
    (run : p.prepareRoots root = .ok (g,labels)) : Receipt g := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  rw [Surface.RootSelection.cached_eq] at run
  exact source ok ((Surface.RootSelection.singleton_iff p root).mpr run)

end ViveProofs.Typing.Producer.Protocol
