-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.ProcedureNames
import Vive.Compiler.Load
import ViveProofs.CoreSyntax.Policy.Retarget
import ViveProofs.CoreSyntax.Policy.Inference

/-! For a limited call at an actual checked PC, recover the
    safety graph, its selected application and the corresponding
    requirement result. A caller without type parameters always
    discharges the requirement during this check. -/
namespace ViveProofs.CoreSyntax.Policy
open Vive.Core (Checked CheckedProc ProcInstance Line)
open Vive.Core.Requirements (Application Inference Table Context)
open Vive.Core.Effects (Permit)
open Inventory (Limited)

structure Review (p : Checked) (q : CheckedProc) (pc : Nat) (ln : Line) (a : Application) (ps : List Permit) where
  site : Limited q pc ln a ps
  safety : Checked
  visits : List ProcInstance
  scope : ∃ unit, unit.checked = p ∧ Vive.Core.Admission.Safety unit safety visits
  caller : CheckedProc
  lookup : safety.findProc? caller.decl.name = some caller
  app : Application
  selected : Selection p q pc a caller app
  placed : Limited caller pc ln app ps
  table : Table
  checked : Vive.Core.Requirements.infer safety visits [] = .ok table
  trace : Inference safety visits [] table
  reviewed : Reviewed trace caller ln app ps

theorem admit (ok : Vive.Core.check source = .ok p) (mem : q ∈ p.procs) (site : Limited q pc ln a ps) :
    Nonempty (Review p q pc ln a ps) := by
  have found : p.findProc? q.decl.name = some q := Vive.Core.findDecl?_named (Vive.Core.check_unique ok) mem
  obtain ⟨unit,s,visits,rfl,stage,table,read,_⟩ := Vive.Core.check_requirements ok
  obtain ⟨target,index,new_,selection,call_⟩ := image stage found site
  have member : target ∈ s.procs := (Vive.Core.findDecl?_member index).1
  obtain ⟨trace,seen⟩ := inferred read member call_
  exact ⟨⟨site,s,visits,⟨unit,rfl,stage⟩,target,index,new_,selection,call_,table,read,trace,seen⟩⟩

theorem Review.concrete (r : Review p q pc ln a ps) (mono : q.decl.params = []) :
    Discharged r.trace.ctx r.app ps := by
  have empty_ : r.caller.decl.params = [] := by rw [r.selected.decl,mono]
  have yes : r.trace.ctx.isConcrete r.caller.decl.name = true := by
    change r.safety.proceduresByName[r.caller.decl.name]?.any (·.decl.params.isEmpty) = true
    rw [Vive.Core.Typing.Contracts.indexed,r.lookup]
    simp [empty_]
  exact r.reviewed.discharged (fun no => Bool.noConfusion (yes.symm.trans no.1))

theorem Review.specialized (r : Review p q pc ln a ps) (mono : r.app.types = []) :
    Discharged r.trace.ctx r.app ps := r.reviewed.monomorphic mono

def Resources (ctx : Context) (a : Application) (ps : List Permit) :=
  ∃ w iso target, ctx.workers = some w ∧ worker w a ∧ ctx.isolation.get = .ok iso ∧
    ctx.program.selectMethod (instanceOf a) = .ok target ∧
    let c := analysis ctx iso
    let slots := parameters c target
    (∀ p ∈ ps, ∃ bound, Resolved ctx.program.records slots p bound) ∧
      (Safe c target ∨ ∃ flow, Vive.Core.Effects.infer c (instanceOf a) false = .ok flow ∧
        ∀ e ∈ flow.effects, Covered ctx.program.records slots ps e)

theorem Discharged.resources (d : Discharged ctx app ps) : Resources ctx app ps := by
  obtain ⟨⟨worker_,enabled,safe⟩,iso,read,h⟩ := d
  obtain ⟨target,sel,bs,bounds,route_⟩ := h
  refine ⟨worker_,iso,target,enabled,safe,read,sel,?_,?_⟩
  · intro p mem
    obtain ⟨_,_,b⟩ := bounds.left mem
    exact ⟨_,b⟩
  · rcases route_ with safe | ⟨flow,run,covers⟩
    · exact .inl safe
    · exact .inr ⟨flow,run,fun e m => (covered_iff bounds).mp (covers e m)⟩

theorem checked_resources (ok : Vive.Core.check source = .ok p) (mem : q ∈ p.procs)
    (site : Limited q pc ln a ps) (mono : q.decl.params = []) :
    ∃ r : Review p q pc ln a ps, Resources r.trace.ctx r.app ps := by
  obtain ⟨r⟩ := admit ok mem site
  exact ⟨r,(r.concrete mono).resources⟩

def ReviewedProgram (p : Checked) :=
  ∀ q ∈ p.procs, ∀ pc ln app ps, Limited q pc ln app ps → Nonempty (Review p q pc ln app ps)

theorem fromModules (run : Vive.Compiler.check ms configure = .ok p) : ReviewedProgram p := by
  obtain ⟨_,_,read_⟩ := Vive.Core.Result.bind_ok run
  obtain ⟨_,_,checked⟩ := Vive.Core.Result.bind_ok read_
  exact fun _ m _ _ _ _ h => admit checked m h

theorem fromFiles (run : Vive.Compiler.fromFiles files cfg = .ok p) : ReviewedProgram p := by
  obtain ⟨_,_,check⟩ := Vive.Core.Result.bind_ok run
  exact fromModules check

theorem fromSource (run : Vive.Compiler.fromSource text = .ok p) : ReviewedProgram p := by
  obtain ⟨_,_,check⟩ := Vive.Core.Result.bind_ok run
  exact fromModules check

end ViveProofs.CoreSyntax.Policy
