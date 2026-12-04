-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Captures
import ViveProofs.CoreSyntax.Policy.Requirement
import ViveProofs.CoreSyntax.Policy.Sites

/-! One limited call enables the requirement pass. Its exact
    use reaches reduction, including when other worker sites
    add capture duties. A deferred use is an initial graph fact. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Checked CheckedProc)
open Vive.Core.Requirements (Inference hasWorkers needsInference prepared_inputs restrictions_included reduce)
open Inventory (Limited restricted)

theorem enabled {p : Checked} (mem : q ∈ p.procs) (site : Limited q pc ln app ps) : hasWorkers p := by
  obtain ⟨hit,limit,_⟩ := site
  obtain ⟨i,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  have active : q.decl.body.any (fun l => l.isolatedCall || l.effectLimit.isSome) :=
    Array.any_eq_true.mpr ⟨pc,i,by simp [eq,limit]⟩
  exact List.any_eq_true.mpr ⟨q,mem,by simp [active]⟩

theorem trigger {p : Checked} (mem : q ∈ p.procs) (site : Limited q pc ln app ps) : needsInference p := by
  simp [needsInference,enabled mem site]

theorem processed (r : Inference p instances seeds table) (mem : q ∈ p.procs) (site : Limited q pc ln app ps) :
    ∃ b ∈ r.bodies, ∃ fs, reduce r.ctx q.decl.name (restricted ln.location app.name app.types ps) = .ok fs ∧
      ∀ f ∈ fs, f ∈ b.roots := by
  obtain ⟨worker_,active⟩ := Option.isSome_iff_exists.mp (r.workers_present (enabled mem site))
  obtain ⟨b,where_,_,proof,read_⟩ := r.sites mem
  obtain ⟨uses,run,all,_⟩ := prepared_inputs proof read_
  change r.workers.elim (pure []) (fun _ => Vive.Core.Parallel.requirements p q) = .ok uses at run
  rw [active] at run
  have needed := restrictions_included run site.submitted
  exact ⟨b,where_,all _ (List.mem_append_left _ (List.mem_append_right _ needed))⟩

def Reviewed (r : Inference p instances seeds table) (caller : CheckedProc)
    (ln : Vive.Core.Line) (app : Vive.Core.Requirements.Application) (ps : List Vive.Core.Effects.Permit) :=
  (pending r.ctx caller.decl.name app ∧
    ∃ b ∈ r.bodies, ⟨caller.decl.name,restricted ln.location app.name app.types ps⟩ ∈ b.roots) ∨
    (¬pending r.ctx caller.decl.name app ∧ Discharged r.ctx app ps)

theorem reviewed (r : Inference p instances seeds table) (mem : q ∈ p.procs) (site : Limited q pc ln app ps) :
    Reviewed r q ln app ps := by
  obtain ⟨b,m,fs,read,kept⟩ := processed r mem site
  have status := (reduce_iff (app := app) (ps := ps) (by rfl)).mp read
  rcases status with ⟨wait_,rfl⟩ | ⟨off,check,_⟩
  · exact .inl ⟨wait_,b,m,kept _ (by simp)⟩
  · exact .inr ⟨off,check⟩

theorem Reviewed.discharged (r : Reviewed trace q ln app ps) (concrete_ : ¬pending trace.ctx q.decl.name app) :
    Discharged trace.ctx app ps := (r.resolve_left (fun h => concrete_ h.1)).2

theorem Reviewed.monomorphic (r : Reviewed trace q ln app ps) (mono : app.types = []) :
    Discharged trace.ctx app ps := r.discharged (fun h => h.2 mono)

theorem inferred (ok : Vive.Core.Requirements.infer p instances seeds = .ok table)
    (mem : q ∈ p.procs) (site : Limited q pc ln app ps) :
    ∃ r : Inference p instances seeds table, Reviewed r q ln app ps := by
  obtain ⟨r⟩ := (Vive.Core.Requirements.inference_iff (trigger mem site)).mp ok
  exact ⟨r,reviewed r mem site⟩

end ViveProofs.CoreSyntax.Policy
