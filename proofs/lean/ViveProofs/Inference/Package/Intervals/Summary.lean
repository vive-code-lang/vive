-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Operations
import ViveProofs.Inference.Package.Intervals.Constants
import ViveProofs.Inference.Package.Load
import ViveProofs.Packages.Promises.Numeric

/-! The rigid package check yields a canonical, satisfiable domain
    contract. Its compatibility decision is equivalent to preserving
    all legal domains satisfying the published requirements. -/

namespace ViveProofs.Inference.Package.Intervals

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (Legal possible_iff empty_accepts)
open Packages.Contracts (Canonical Widens implies_iff)
open ViveProofs.Parser (Reads reads_bind finish_iff)
open ViveProofs.Effects.Generation (lifted)
open Vive.Core.Result (bind_ok)
open scoped Persistence

def block (row : Inferred) : Array Stmt := match row.work.function.body with | .statements xs => xs | _ => #[]

def context (row : Inferred) (q : Problem) (sites : SiteMap ExprInfo) : Constants :=
  ⟨row.work.path,q.env,row.stored,sites,q.binder?,q.needs⟩

theorem collected {row : Inferred} (check : Reads (Elaboration.finish row) q f z) (symbolic : q.binder?.isSome) :
    ∃ sites state out,
      Reads row.resolveSites {q with path := row.work.path} sites state ∧
      constants (context row q sites) (block row) = .ok out ∧ z.needs = out.needs ∧ f.exprs = out.exprs := by
  unfold Elaboration.finish at check
  obtain ⟨_,_,set,pass⟩ := (reads_bind ..).mp check
  cases set
  obtain ⟨_,_,load,pass⟩ := (reads_bind ..).mp pass
  cases load
  obtain ⟨sites,state,read,pass⟩ := (reads_bind ..).mp pass
  obtain ⟨_,_,_,pass⟩ := (reads_bind ..).mp pass
  obtain ⟨_,_,_,pass⟩ := (reads_bind ..).mp pass
  obtain ⟨out,_,fold,pass⟩ := (reads_bind ..).mp pass
  refine ⟨sites,state,out,read,lifted fold,?_⟩
  simp only [symbolic,↓reduceIte] at pass
  obtain ⟨_,_,save,pass⟩ := (reads_bind ..).mp pass
  cases save
  refine ⟨(Persistence.Preserving.building (by retains_types) pass).needs,?_⟩
  obtain ⟨_,_,_,ret⟩ := (reads_bind ..).mp pass
  cases ret
  rfl

structure Trace (w : Work) (a : Ty) (f : CheckedFunction) (r : NumericRequirements)
    (row : Inferred) (q solved : Problem) (sites : SiteMap ExprInfo) (out : Constants) : Prop where
  initial : ∃ checker, prepare #[w] {} {} = .ok checker ∧ Reads (infer w) {checker.problem with binder? := some a} row q
  source : row.work = w
  binder : q.binder? = some a
  start : q.needs = {}
  operation : Reads solveConstraints q () solved
  required : ∀ d, Legal d → (solved.needs.accepts d ↔ Requirements q solved.store d)
  resolved : ∃ z, Reads row.resolveSites {solved with path := row.work.path} sites z
  folded : constants (context row solved sites) (block row) = .ok out
  finish : ∃ z, Reads (Elaboration.finish row) solved f z ∧ z.needs = out.needs
  emitted : f.exprs = out.exprs
  result : r = out.needs

theorem trace (ok : Solved w a f r) : ∃ row q closed sites out, Trace w a f r row q closed sites out := by
  obtain ⟨checker,z,prep,pass,rfl⟩ := ok
  unfold Work.solveBody at pass
  obtain ⟨row,q,read,pass⟩ := (reads_bind ..).mp pass
  obtain ⟨_,closed,solve,finish⟩ := (reads_bind ..).mp pass
  have generation := (Persistence.infer_keeps w).building read
  have ready := (Persistence.solve_keeps.success solve).carries
  have b : q.binder? = some a := generation.carries.binder
  have empty_ : checker.problem.needs = {} := congrArg Problem.needs (Headers.prepared prep).same
  have before : q.needs = {} := generation.needs.trans empty_
  obtain ⟨sites,state,out,res,fold,eq,emitted⟩ := collected finish (by simp [ready.binder,b])
  obtain ⟨_,_,_,body⟩ := Persistence.infer_input read
  refine ⟨row,q,closed,sites,out,⟨checker,prep,read⟩,Persistence.generate_source body,b,before,solve,?_,
    ⟨state,res⟩,fold,⟨z,finish,eq⟩,emitted,eq⟩
  intro d legal
  rw [(solved solve).2 d legal,before,and_iff_right (empty_accepts legal)]

theorem Trace.bounds (h : Trace w a f r row q closed sites out) : Bounds r := by
  have before : Bounds q.needs := h.start.symm ▸ empty
  have valid := (Intervals.solved h.operation).1 before
  rw [h.result]
  exact folded_bounds h.folded valid

theorem solved_bounds (ok : Solved w a f r) : Bounds r :=
  let ⟨_,_,_,_,_,h⟩ := trace ok
  h.bounds

theorem scheme_result (ok : checkScheme path src d = .ok r) : ∃ w a f, Solved w a f r ∧ r.possible := by
  unfold checkScheme at ok
  obtain ⟨⟨w,a⟩,_,ok⟩ := bind_ok ok
  obtain ⟨checker,prep,ok⟩ := bind_ok ok
  obtain ⟨⟨f,z⟩,read,ok⟩ := bind_ok ok
  simp only at ok
  split at ok <;> cases ok
  exact ⟨w,a,f,⟨checker,z,prep,finish_iff.mp read,rfl⟩,by assumption⟩

theorem checkScheme_canonical (ok : checkScheme path src d = .ok r) : Canonical r := by
  obtain ⟨_,_,_,body,sat⟩ := scheme_result ok
  exact (solved_bounds body).canonical sat

theorem checkScheme_possible (ok : checkScheme path src d = .ok r) : ∃ domain, Legal domain ∧ r.accepts domain :=
  let can := checkScheme_canonical ok
  (possible_iff can.normalized).mp can.possible

theorem checkScheme_implies_iff (ok : checkScheme path src d = .ok r) (new : NumericRequirements) :
    r.implies new ↔ Widens r new := implies_iff (checkScheme_canonical ok)

theorem check_iff_domain (c : Contract decl fn b) (one : src.declarations = #[decl]) (path : String)
    (r : NumericRequirements) :
    checkScheme path src decl = .ok r ↔ SelfContained path decl fn b ∧
      (∃ w a f, Opened path src (Templates.plan {} path decl fn b) w a ∧ Solved w a f r) ∧
      (∃ d, Legal d ∧ r.accepts d) := by
  rw [c.check_iff one]
  constructor
  · rintro ⟨self,possible,w,a,f,open_,checked⟩
    exact ⟨self,⟨w,a,f,open_,checked⟩,(possible_iff (solved_bounds checked).normalized).mp possible⟩
  · rintro ⟨self,⟨w,a,f,open_,checked⟩,domains⟩
    exact ⟨self,(possible_iff (solved_bounds checked).normalized).mpr domains,⟨w,a,f,open_,checked⟩⟩

theorem archive_canonical (ok : Vive.Surface.Package.Interface.fromApi api = .ok m) {k : String}
    (hit : m.schemes[k]? = some t) : Canonical t.requirements := by
  obtain ⟨_,_,_,_,defn⟩ := (Signatures.coherent ok).schemes k t hit
  exact checkScheme_canonical defn.checked

theorem archive_implies_iff (ok : Vive.Surface.Package.Interface.fromApi api = .ok m) {k : String}
    (hit : m.schemes[k]? = some t) (new : NumericRequirements) :
    t.requirements.implies new ↔ Widens t.requirements new := implies_iff (archive_canonical ok hit)

end ViveProofs.Inference.Package.Intervals
