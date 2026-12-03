-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Iteration

/-! At termination the forest is itself closed under all the
    source clauses, and every compatible set of assignments
    embeds into it on the original signature cells. Its model
    therefore gives precisely the least information required
    by the initial annotations and the conditional equations. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

private structure Finished (n : Nat) (ds : Array Decl) (rules : Rules) (p : Meaning) (ctx : Data) (f : Forest) : Prop where
  size : n ≤ f.nodes.size
  bounded : Bounded f.nodes
  retained : Implies (Fits f.nodes) (fits ctx)
  satisfied : Satisfies (Fits f.nodes) ds rules
  extends_ : Embeds n p f

private theorem finish (spec : Scans lang n ds rules) (p : Meaning) (inhabited_ : ExistsModel p) (laws : Satisfies p ds rules)
    (ctx : Data) (work : PrivateInputs.Agenda) (same : language ctx = lang) (size : n ≤ width ctx) (bound : bounded ctx)
    (clean : ctx.deferred = {}) (active : Watching.Ready n ctx.forest work) (model : Embeds n p ctx.forest)
    (seen : Accounted ds rules ctx.forest work) : Finished n ds rules p ctx (run ds ctx work) := by
  induction ctx, work using run.induct ds with
  | case1 ctx work empty =>
    rw [run_empty empty]
    exact ⟨size,bound,fun _ h => h,seen.finished empty,model⟩
  | case2 ctx work i rest todo z ih =>
    have step := spec.turn ctx same size bound clean todo
    have ready := active.pop todo
    have law := laws.selected i
    have extends_ := step.extend p model law
    have done_ := step.accepted p inhabited_ model law ready
    have kept := seen.turn todo spec.scope active step done_
    have old : z.deferred = ctx.deferred.erase i := step.growth.replacements
    have next := ih (step.growth.language.trans same) step.size step.growth.bounded (by simp [old,clean])
      (step.growth.tracking.ready size ready) extends_ kept
    rw [run_cons todo]
    exact ⟨next.size,next.bounded,fun σ ok => step.growth.retains σ (next.retained σ ok),next.satisfied,next.extends_⟩

structure Resolution (n : Nat) (models : Meaning) (forest : Forest) : Prop where
  bounded : Bounded forest.nodes
  size : n ≤ forest.nodes.size
  sound : Implies (Fits forest.nodes) models
  complete : Embeds n models forest

def ModelSet (q : Problem) := Solutions (Model q.store)

abbrev Exact (q : Problem) (ds : Array Decl) (rules : Rules) := Resolution q.store.size (ModelSet q ds rules)

theorem discover_exact (spec : Scans (language (context q)) q.store.size ds req)
    (bound : Bounded q.store.forest.nodes) (compatible : ExistsModel (ModelSet q ds req)) :
    Exact q ds req (discover q ds) := by
  let models := ModelSet q ds req
  have all : Closed (Model q.store) ds req models := closed _ _ _
  have result := finish spec models compatible all.all (context q) (initial q.store.forest ds.size)
    rfl (Nat.le_refl _) bound rfl (Watching.initial_ready _ _ bound) (Embeds.initial all.initial) (.initial ds _ _)
  have final_ : Closed (Model q.store) ds req (Fits (discover q ds).nodes) := ⟨result.retained,result.satisfied⟩
  exact ⟨result.bounded,result.size,final_.included,result.extends_⟩

end ViveProofs.Inference.Discovery.Conditional
