-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel
import Vive.C.Views.Worker.Passage

/-! Enter a nested scalar worker with its original parameter
    routes and pointer updates. The absence of subwindows makes
    argument construction independent of the byte heap. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Program C.Views.Mapping
variable {find : Resolver} {w : Worker} {ks : List Saved}
variable {s : Slots} {m : Heap} {k : C.Views.Mapping.Target}

private theorem heap_free (routes : List Call.Route) (simple : ∀ r ∈ routes, r.window = none) :
    Call.gather vars s m routes = Call.gather vars s #[] routes := by
  have eq : routes.mapM (Call.Route.pass vars s m) = routes.mapM (Call.Route.pass vars s #[]) := by
    induction routes with
    | nil => rfl
    | cons h t ih =>
      have flat := simple h (.head _)
      have tail := ih (fun r mem => simple r (.tail _ mem))
      simp [List.mapM_cons,Call.Route.pass,flat,tail]
  exact congrArg (Option.map List.toArray) eq

def pushing (caller : Worker) (s : Slots) (c : C.Views.Mapping.Target) (site : Call.Site) : Saved :=
  ⟨caller,s,c.routes,site⟩

theorem enter_target (row : w.fetch l = some (.call site)) (ready : site.preflight = none)
    (resolved : find site.symbol = some k.callee) (args : site.routes w.vars k.worker.params = some k.routes) :
    advance find w ⟨l,s,m⟩ ks = (k.load w.vars s).elim .undefined fun a =>
      .go k.worker ⟨k.worker.entry,a,m⟩ (pushing w s k site::ks) := by
  have heap := heap_free (vars:=w.vars) (s:=s) (m:=m) k.routes k.direct
  unfold C.Views.Mapping.Target.worker at args
  cases hit : Call.gather w.vars s #[] k.routes
  all_goals simp [advance,ordinary,row,Program.enter,Call.Site.rejected,ready,resolved,args,heap,hit,select,k.plain,
    C.Views.Mapping.Target.load,C.Views.Mapping.Target.worker,pushing,C.Views.initial]

theorem apply_guard (row : w.fetch l = some (.calculation (.guarded g))) :
    advance find w ⟨l,s,m⟩ ks = (handled g w.vars s).elim .undefined fun (ok,next) =>
      .go w ⟨if ok then g.finish else g.refusal,next,m⟩ ks := by
  simp only [advance,ordinary,row,calculate,Calculation.step,Guarded.step,handled,compute]
  cases h : C.Views.test (lookup w.vars s) g.condition with
  | none => rfl
  | some ok =>
    cases ok
    · cases v : C.Views.value (lookup w.vars s) g.expr with
      | none => rfl
      | some x =>
        simp only [Option.bind_eq_bind,Option.some_bind,Bool.false_eq_true,ite_false]
        cases val : putWord w.vars s g.dst x <;> rfl
    · rfl

end ViveProofs.Renderer.Views.Mapping
