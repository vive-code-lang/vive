-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Inventory
import Vive.Core.Check.Names

/-! Every selected declaration is exactly the one returned by lookup
    in the selected graph, including after pruning and visibility restoration. -/
namespace ViveProofs.Packages.WorkerLookup
open Vive.Core KeyLower

def Exact (graph : Checked) := ∀ q ∈ graph.procs, graph.findProc? q.decl.name = some q

private theorem indexed {which : String → Option CheckedProc}
    (ok : ∀ q ∈ graph.procs, which q.decl.name = some q) : Exact graph := by
  intro q m
  cases atName : graph.findProc? q.decl.name with
  | none =>
    rw [Checked.findProc?_eq] at atName
    have no := List.find?_eq_none.mp atName _ m
    simp at no
  | some earlier =>
    obtain ⟨prev,name⟩ := findDecl?_member atName
    rw [←ok earlier prev,name,ok q m]

private theorem source {p : Checked} {used : List ProcInstance}
    (mapped : used.mapM (p.procedure ·.name) = .ok bodies) :
    ∀ b ∈ bodies, p.findProc? b.decl.name = some b := by
  intro b m
  obtain ⟨_,_,got⟩ := Result.mapM_produced mapped m
  rw [Instances.procedure_name got]
  exact Instances.procedure_iff.mp got

theorem reused (ran : sourceGraph? p all = .ok (some graph)) :
    Exact graph ∧ ∀ b ∈ graph.procs, p.findProc? b.decl.name = some b := by
  have origin := source (sourceGraphWith_results ran).2.1
  exact ⟨indexed origin,origin⟩

theorem pruned {img : ConcreteImage} (ran : img.prune checked entry others = .ok graph) : Exact graph := by
  obtain ⟨used,_,rest⟩ := Result.bind_ok ran
  obtain ⟨bodies,got,done⟩ := Result.bind_ok rest
  let hide := fun b : CheckedProc =>
    if img.privateNames.contains b.decl.name then {b with decl := {b.decl with isPrivate := true}} else b
  have name (b) : (hide b).decl.name = b.decl.name := by unfold hide; split <;> rfl
  change (.ok {checked with procs := if img.privateNames.isEmpty then bodies else bodies.map hide} : Result Checked) = .ok graph at done
  split at done <;> cases done
  · exact indexed (source got)
  apply indexed (which := fun n => (checked.findProc? n).map hide)
  intro b m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  rw [name,source got q h]
  rfl

theorem specialized {p : Checked} (ran : p.specializeRoots roots imageLayout = .ok (graph,named)) : Exact graph := by
  cases roots with
  | nil => cases ran; simp [Exact]
  | cons entry rest =>
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨origin,kept,ran⟩ := Result.bind_ok ran
    cases origin with
    | some _ => cases ran; exact (reused kept).1
    | none =>
      rcases lowerInstances_prune ran with ⟨bad,_⟩ | ⟨_,_,_,_,_,_,_,done⟩
      · contradiction
      exact pruned done

theorem prepared {p : Checked} (ran : p.prepareRoots root = .ok (graph,named)) : Exact graph := by
  rw [Surface.RootSelection.cached_eq] at ran
  exact specialized ((Surface.RootSelection.singleton_iff p root).mpr ran)

end ViveProofs.Packages.WorkerLookup
