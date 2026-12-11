-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Publish
import ViveProofs.Inference.Templates.Usage
import ViveProofs.Inference.Templates.Sources

/-! For successful module checking, identify the actual request
    queue and the ordered occurrences it resolved. There is one
    additional checked function per distinct declaration and nominal
    argument. Its source, signature and all its requesting sites come
    from those occurrences. This applies to all accepted body forms. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Sequence)
open Persistence (Progress)
open Vive.Core.Result (bind_ok)

def Expansion (units : Array Input) (work : Array Work) (ts : Table) (first : Problem) (s : Instances) (q : Problem) :=
  ∃ u rows v z,
    Reads (privateInputs (work.map (·.decl))) first () u ∧ Reads (work.mapM infer) u rows v ∧
    Reads solveConstraints v () z ∧ Reads (Pass.Recursion.loop (Instances.step units ts) {rows}) z s q

structure Report (units : Array Input) (ws : Array Work) (ts : Table) (pub : Visible)
    (first : Problem) (s : Instances) (q : Problem) (log : List Occurrence) (fs : Array CheckedFunction) : Prop where
  expansion : Expansion units ws ts first s q
  environment : q.env = first.env
  complete : Complete ws.size ts log s q
  demands : Demanded ts pub log
  origins : Attached s fs
  published : Published first.env ws.size ts log s.names fs

private theorem bodies (h : Sequence infer xs q ys z) : Progress q z ∧ ys.length = xs.length := by
  induction h with
  | nil => exact ⟨.refl _, rfl⟩
  | cons one _ ih => exact ⟨((Persistence.infer_keeps _).success one).then ih.1, by simp [ih.2]⟩

private theorem usable (first : Usable q) (stage : Progress q u) (solver : Reads solveConstraints u () z) : Usable z :=
  ⟨solved solver (stage.carries.binder.trans first.ready.plain) (stage.carries.requests first.ready.required),
    (stage.then (Persistence.solve_keeps.success solver)).update.interned first.cached⟩

theorem before_queue {ws : Array Work} (init : Usable first) (input : Reads (privateInputs ds) first () u)
    (generated : Reads (ws.mapM infer) u rows v) (solve : Reads solveConstraints v () q) :
    Usable q ∧ q.env = first.env ∧ rows.size = ws.size := by
  have inputs := (Persistence.privateInputs_keep ds).success input
  obtain ⟨added, size⟩ := bodies (Sequence.array generated)
  exact ⟨usable init (inputs.then added) solve, ((inputs.then added).then (Persistence.solve_keeps.success solve)).env, size⟩

theorem solve_report_roots (plans : Elaboration.Templates.collect units first.env pub = .ok ts)
    (ok : Reads (solveGroup units work ts pub) first (fs, names) z) (init : Usable first) :
    ∃ s q log, Report units work ts pub first s q log fs ∧ names = Std.HashSet.ofList s.origins.keys := by
  unfold solveGroup at ok
  obtain ⟨_, _, input, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨rows, _, generated, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_, _, solver, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨s, q, loop, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨_, u, demand, ok⟩ := (reads_bind ..).mp ok
  obtain ⟨out, _, emitted, ok⟩ := (reads_bind ..).mp ok
  cases ok
  obtain ⟨ready, env, size⟩ := before_queue init input generated solver
  have same := (Persistence.expanded loop).across.env.trans env
  obtain ⟨log, full⟩ := expanded (env.symm ▸ plans) ready loop
  rw [size] at full
  obtain ⟨all, eq⟩ := (used_iff full.2.targets ts pub q u).mp demand
  subst u
  have entries := full.publish (.refl _) emitted
  rw [same] at entries
  exact ⟨s, q, log, ⟨⟨_, _, _, _, input, generated, solver, loop⟩, same, full, all, attached emitted, entries⟩,rfl⟩

theorem solve_report (plans : Elaboration.Templates.collect units first.env pub = .ok ts)
    (ok : Reads (solveGroup units work ts pub) first (fs, names) z) (init : Usable first) :
    ∃ s q log, Report units work ts pub first s q log fs := by
  obtain ⟨s,q,log,report,_⟩ := solve_report_roots plans ok init
  exact ⟨s,q,log,report⟩

theorem usable_checker (ok : prepare work env ext ts = .ok checker) : Usable checker.problem := by
  have header := Headers.prepared ok
  have empty : checker.problem.templateCalls = #[] := congrArg Problem.templateCalls header.same
  have plain : checker.problem.binder? = none := congrArg Problem.binder? header.same
  exact ⟨⟨plain, by simp [Persistence.HasRequirements, empty], by simp [empty]⟩, .valid header.catalog.frame.valid⟩

/-- Evidence ties the emitted workers to this preparation and the
    requested instance queue of the ordinary compiler. -/
def Results (units : Array Input) (env : TypeEnv) (ext pub : Visible) (out : CheckedModule) :=
  let ts := schemes env units
  let ws := workList units
  ∃ checker s q log, Elaboration.Templates.collect units env pub = .ok ts ∧ prepare ws env ext ts = .ok checker ∧
    Report units ws ts pub checker.problem s q log out.functions

theorem checkPrepared_instances (ok : checkPrepared units env ext pub = .ok out) : Results units env ext pub out := by
  unfold checkPrepared at ok
  obtain ⟨ts, plans, ok⟩ := bind_ok ok
  cases (collect_headers plans).2
  obtain ⟨checker, init, ok⟩ := bind_ok ok
  obtain ⟨⟨⟨fs, names⟩, z⟩, solved, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  obtain ⟨_, _, ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  have input : checker.problem.env = env := (Headers.prepared init).env
  obtain ⟨s, q, log, result⟩ := solve_report (input.symm ▸ plans) (ViveProofs.Parser.finish_iff.mp solved) (usable_checker init)
  exact ⟨checker, s, q, log, plans, init, result⟩

theorem checkProgram_instances (ok : checkProgram units imports = .ok out) :
    ∃ env, environment units imports = .ok env ∧ Results units env {} {} out := by
  obtain ⟨env, init, checked⟩ := bind_ok ok
  exact ⟨env, init, checkPrepared_instances checked⟩

end ViveProofs.Inference.Templates
