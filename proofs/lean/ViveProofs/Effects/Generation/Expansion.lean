-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Generation.Headers
import ViveProofs.Effects.Generation.Work
import ViveProofs.Effects.Generation.Specialization

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- The solver has supplied a row, its lexical task flag, and the
    requests needed to substitute its template references. -/
structure Ready (row : Inferred) (q : Problem) : Prop where
  shape : row.work.decl.value = .function row.work.function
  inferred : ∃ s t, Reads (infer row.work) s row t
  task : row.task ↔ InBody row.work.function.body
  covered : RowCovered row
  pending : Pending row q

theorem ready_of_infer (read : Reads (infer w) q row z) (decl : w.decl.value = .function w.function) :
    Ready row z := by
  have h := infer_produced read
  rw [← h.generated.source] at decl read
  exact ⟨decl,⟨q,z,read⟩,h.generated.source ▸ h.generated.task,h.generated.calls,h.pending⟩

theorem Ready.grow (h : Ready row q) (shift : Queue q z) : Ready row z :=
  ⟨h.shape,h.inferred,h.task,h.covered,h.pending.grow shift⟩

theorem infer_all (reads : Sequence infer ws q rows z) (shapes : ∀ w ∈ ws, w.decl.value = .function w.function) :
    Queue q z ∧ ∀ row ∈ rows, Ready row z := by
  induction reads with
  | nil => exact ⟨.same rfl rfl,by simp⟩
  | cons head _ ih =>
    have first := infer_produced head
    obtain ⟨later,good⟩ := ih (fun w mem => shapes w (.tail _ mem))
    refine ⟨first.queue.then later,?_⟩
    intro row mem
    cases mem with
    | head => exact (ready_of_infer head (shapes _ (.head _))).grow later
    | tail _ inRest => exact good row inRest

private theorem made_function (h : Templates.instantiate tmpl arg name = .ok d) : ∃ f, d.value = .function f := by
  unfold Templates.instantiate at h
  split at h
  · split at h
    · obtain ⟨_,_,eq⟩ := Vive.Core.Result.bind_ok h
      cases Except.ok.inj eq
      exact ⟨_,rfl⟩
    · cases h
  · cases h

structure Extended (old : Instances) (request : TemplateCall) (plan : Instances) (q z : Problem) : Prop where
  queue : Queue q z
  advanced : plan.cursor = old.cursor + 1
  record : ∃ name, plan.target = (old.record request name).target
  rows : plan.rows = old.rows ∨ ∃ row, plan.rows = old.rows.push row ∧ Ready row z

theorem Extended.before (prior : Queue q u) (step : Extended old r plan u z) : Extended old r plan q z :=
  ⟨prior.then step.queue,step.advanced,step.record,step.rows⟩

theorem resolve_extends (ok : Reads (Instances.resolve sources ts old req) q plan z) :
    Extended old req plan q z := by
  unfold Instances.resolve at ok
  obtain ⟨_,_,path,ok⟩ := (reads_bind ..).mp ok
  apply Extended.before (Records.success (e := False) (by preserves_scopes) path).queue
  obtain ⟨arg,_,arg_,ok⟩ := (reads_bind ..).mp ok
  apply Extended.before ((instanceArgument_records req).success arg_).queue
  cases cached : old.names[(req.template.text,arg)]? <;> simp only [cached,pure_bind] at ok
  case some name =>
    cases ok
    exact ⟨.same rfl rfl,rfl,⟨name,rfl⟩,.inl rfl⟩
  case none =>
    obtain ⟨d,_,build,ok⟩ := (reads_bind ..).mp ok
    apply Extended.before (Records.success (e := False) (by preserves_scopes) build).queue
    obtain ⟨f,source⟩ := made_function (lifted build)
    simp only [source,pure_bind] at ok
    obtain ⟨_,_,header,ok⟩ := (reads_bind ..).mp ok
    apply Extended.before ((formals_records _).success header).queue
    obtain ⟨_,_,update,ok⟩ := (reads_bind ..).mp ok
    apply Extended.before (Records.success (e := False) (by preserves_scopes) update).queue
    obtain ⟨row,_,read,ok⟩ := (reads_bind ..).mp ok
    have fresh := infer_produced read
    obtain ⟨_,_,solve,ok⟩ := (reads_bind ..).mp ok
    have solved := (solve_records.success solve).queue
    cases ok
    refine ⟨fresh.queue.then solved, rfl, ?_,.inr ⟨row,rfl,(ready_of_infer read source).grow solved⟩⟩
    exact ⟨req.template.text ++ "$instance" ++ toString old.names.size,rfl⟩

def targetAt (plan : Instances) (owner : String) (key : Nat × Nat) := (plan.target.getD owner {})[key]?

theorem record_target (plan : Instances) (r name fn site) :
    targetAt (plan.record r name) fn site =
      if r.functionName = fn ∧ r.site.key = site then some name else targetAt plan fn site := by
  by_cases owner : r.functionName = fn <;> by_cases key : r.site.key = site <;>
    simp [targetAt, Instances.record, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_alter,
      Std.HashMap.getElem?_insert,owner,key]

theorem step_iff (s ts plan) :
    Reads (Instances.step s ts plan) q stage z ↔
      match stage with
      | .done last => ¬plan.cursor < q.templateCalls.size ∧ last = plan ∧ z = q
      | .yield next => ∃ h : plan.cursor < q.templateCalls.size,
          Reads (plan.resolve s ts q.templateCalls[plan.cursor]) q next z := by
  simp only [Instances.step, reads_bind, ViveProofs.Parser.reads_get, and_assoc, exists_eq_left']
  by_cases h : plan.cursor < q.templateCalls.size <;> cases stage <;> simp [h,eq_comm]

def Written (plan : Instances) (req : TemplateCall) := targetAt plan req.functionName req.site.key ≠ none

theorem Extended.written (u : Extended old r plan q z) (req : TemplateCall) :
    Written plan req ↔ Written old req ∨ (r.functionName = req.functionName ∧ r.site.key = req.site.key) := by
  obtain ⟨name,eq⟩ := u.record
  have same := show targetAt plan req.functionName req.site.key =
      targetAt (old.record r name) req.functionName req.site.key by simp only [targetAt,eq]
  unfold Written
  rw [same,record_target]
  split <;> simp_all

def Processed (plan : Instances) (q : Problem) :=
  ∀ i, i < plan.cursor → ∀ req, q.templateCalls[i]? = some req → Written plan req

theorem Extended.processed (lt : old.cursor < q.templateCalls.size)
    (u : Extended old q.templateCalls[old.cursor] plan q z) (prior : Processed old q) : Processed plan z := by
  intro i hi req hit
  rw [u.advanced] at hi
  rw [u.queue.index (by omega)] at hit
  rw [u.written]
  by_cases head : i = old.cursor
  · subst i
    simp only [Array.getElem?_eq_getElem lt,Option.some.injEq] at hit
    cases hit
    exact .inr ⟨rfl,rfl⟩
  · exact .inl (prior i (by omega) req hit)

def ValidRows (xs : Array Inferred) (q : Problem) := ∀ x ∈ xs, Ready x q

theorem Extended.ready (u : Extended old r plan q z) (ready : ValidRows old.rows q) : ValidRows plan.rows z := by
  intro row mem
  rcases u.rows with eq | ⟨new,eq,ok⟩
  · rw [eq] at mem
    exact (ready row mem).grow u.queue
  · rw [eq,Array.mem_push] at mem
    rcases mem with earlier | rfl
    · exact (ready row earlier).grow u.queue
    · exact ok

theorem Extended.retained (u : Extended old r plan q z) : old.rows.toList <+: plan.rows.toList := by
  rcases u.rows with eq | ⟨new,eq,ok⟩ <;> simp [eq]

structure Expanded (rows : Array Inferred) (q : Problem) (plan : Instances) (z : Problem) : Prop where
  queue : Queue q z
  retained : rows.toList <+: plan.rows.toList
  ready : ValidRows plan.rows z
  written : ∀ req ∈ z.templateCalls, Written plan req

private theorem expansion (path : ViveProofs.Parser.Steps (fun plan => Reads (Instances.step units ts plan)) start q plan z)
    (ready : ValidRows start.rows q) (seen : Processed start q) : Expanded start.rows q plan z := by
  induction path with
  | done h =>
    obtain ⟨stop,rfl,rfl⟩ := (step_iff ..).mp h
    refine ⟨.same rfl rfl,by simp,ready,?_⟩
    intro req mem
    obtain ⟨i,lt,at_⟩ := Array.getElem_of_mem mem
    exact seen i (by omega) req (by simp [lt,at_])
  | more first _ ih =>
    obtain ⟨lt,run⟩ := (step_iff ..).mp first
    have step := resolve_extends run
    have rest := ih (step.ready ready) (step.processed lt seen)
    exact ⟨step.queue.then rest.queue,step.retained.trans rest.retained,rest.ready,rest.written⟩

/-- Successful expansion retains every original row in order and binds
    every occurrence, including requests generated by new instances. -/
theorem expanded (ready : ValidRows rows q)
    (run : Reads (Pass.Recursion.loop (Instances.step units ts) {rows}) q plan z) :
    Expanded rows q plan z := by
  apply expansion ((ViveProofs.Parser.loop_iff _).mp run) ready
  simp [Processed]

theorem Expanded.filled (out : Expanded rows q plan z) (h : row ∈ plan.rows) :
    Filled row z.templates (plan.target.getD row.work.decl.name.text {}) := by
  intro key v n site hit
  obtain ⟨req,mem,owner,at_,_⟩ := (out.ready row h).pending key v n site hit
  simpa only [Written,targetAt,owner,at_] using out.written req mem

end ViveProofs.Effects.Generation
