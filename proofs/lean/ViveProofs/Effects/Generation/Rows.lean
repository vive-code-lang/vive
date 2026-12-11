-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Bodies
import ViveProofs.Effects.Generation.Headers
import ViveProofs.Effects.Generation.Statements
import ViveProofs.Effects.Generation.Sites
import ViveProofs.Effects.Generation.Folding

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

def InBody : FunctionBody → Prop
  | .statements xs => InBlock xs
  | _ => False

theorem checkBody_records (w : Work) : Records (InBody w.function.body) w.checkBody := by
  unfold Work.checkBody
  cases w.function.body <;> simp only [InBody]
  case statements xs =>
    apply Records.after (statements_records xs true)
    intro _
    preserves_scopes
  all_goals preserves_scopes

/-- The edge set in each newly inferred row covers its resolved procedure sites. -/
def RowCovered (row : Inferred) :=
  ∀ (k : Nat × Nat) (v : Var) (name : String),
    row.exprs[k]? = some (v, some (.procedure name)) → name ∈ row.calls

structure Generated (work : Work) (row : Inferred) : Prop where
  source : row.work = work
  task : row.task ↔ InBody work.function.body
  calls : RowCovered row

private theorem call_set (names : Std.HashSet String) : n ∈ names.toArray ↔ n ∈ names := by
  change n ∈ names.fold Array.push #[] ↔ _
  rw [Std.HashSet.fold_eq_foldl_toList, List.foldl_push]
  simp [Std.HashSet.mem_toList]

def Pending (row : Inferred) (q : Problem) :=
  Requested q.templates row.work.decl.name.text row.exprs q.templateCalls

theorem Pending.grow (p : Pending row q) (h : Queue q z) : Pending row z := by
  unfold Pending
  rw [h.templates]
  exact Requested.grow p h.ordered

structure Produced (w : Work) (row : Inferred) (q z : Problem) : Prop where
  generated : Generated w row
  queue : Queue q z
  pending : Pending row z

theorem Produced.before (earlier : Queue u q) (h : Produced w row q z) : Produced w row u z :=
  ⟨h.generated,earlier.then h.queue,h.pending⟩

private theorem generated_body (h : Reads (w.generate sig result) q row z) :
    Produced w row q z ∧ (InBody w.function.body → Concurrency.parentResult q.env result) := by
  unfold Work.generate at h
  obtain ⟨_,initial,reset,rest⟩ := (reads_bind ..).mp h
  obtain ⟨_,body,params,rest⟩ := (reads_bind ..).mp rest
  obtain ⟨_,done_,body_,snapshot⟩ := (reads_bind ..).mp rest
  have noTask : initial.task = false := by cases reset; rfl
  have covered : Covered initial := by cases reset; simp [Covered,Work.start]
  have entering : Change initial body False := Records.success (by preserves_scopes) params
  have trace := entering.then ((checkBody_records w).success body_)
  have owner : initial.functionName = w.decl.name.text := by cases reset; rfl
  have same : Queue q initial := by cases reset; exact .same rfl rfl
  have empty : Queued initial := by cases reset; simp [Queued,Requested,Work.start]
  have requested := trace.queued empty
  unfold Queued at requested
  rw [trace.owner,owner] at requested
  constructor
  · cases snapshot
    refine ⟨?_,same.then trace.queue,requested⟩
    exact ⟨rfl,by simpa [noTask] using trace.task,
      fun k v n hit => (call_set _).mpr (trace.covered covered k v n hit)⟩
  · intro scope_
    have eligible := trace.parent (.inr scope_)
    cases reset
    exact eligible

theorem generate_produced (h : Reads (w.generate sig result) q row z) : Produced w row q z :=
  (generated_body h).1

theorem generate_parent {w : Work} (h : Reads (w.generate sig result) q row z) (site : InBody w.function.body) :
    Concurrency.parentResult q.env result := (generated_body h).2 site

theorem generate_row (h : Reads (w.generate sig result) q row z) : Generated w row :=
  (generate_produced h).generated

local macro "pass_prefix" h:ident : tactic => `(tactic|
  first
    | (rw [reads_bind] at $h:ident; obtain ⟨_,_,_,$h:ident⟩ := $h:ident)
    | split at $h:ident)

theorem infer_produced (h : Reads (infer w) q row z) : Produced w row q z := by
  unfold infer at h
  repeat' first
    | exact generate_produced h
    | (rw [reads_bind] at h
       obtain ⟨_,_,stage,h⟩ := h
       apply Produced.before (Records.success (e := False) (by preserves_scopes) stage).queue)
    | split at h

theorem infer_row (h : Reads (infer w) q row z) : Generated w row :=
  (infer_produced h).generated

structure Finished (row : Inferred) (f : CheckedFunction) : Prop where
  decl : f.decl = row.work.decl
  path : f.path = row.work.path
  calls : f.calls = row.calls
  task : f.effects = if row.task then #["spawn"] else #[]

theorem finish_row (h : Reads (Elaboration.finish row) q f z) : Finished row f := by
  unfold Elaboration.finish at h
  repeat' first
    | (rw [ViveProofs.Parser.reads_pure] at h; obtain ⟨rfl,_⟩ := h; exact ⟨rfl,rfl,rfl,by simp [*]⟩)
    | pass_prefix h

theorem Finished.spawn (out : Finished row f) : "spawn" ∈ f.effects ↔ row.task := by
  rw [out.task]
  split <;> simp_all

/-- After solving a single body, its intrinsic requirement is exactly the
    presence of a lexical task scope. Typed procedure sites found during
    generation are among the edges passed to transitive effect inference. -/
theorem infer_finish (body : Reads (infer w) q row z) (emit : Reads (Elaboration.finish row) u f y) :
    f.decl = w.decl ∧ ("spawn" ∈ f.effects ↔ InBody w.function.body) ∧
      ∀ (k : Nat × Nat) v n, row.exprs[k]? = some (v,some (.procedure n)) → n ∈ f.calls := by
  have generated := infer_row body
  have finished := finish_row emit
  exact ⟨finished.decl.trans (congrArg Work.decl generated.source), finished.spawn.trans generated.task,
    finished.calls ▸ generated.calls⟩


/-- Resolving types and folding constants preserve the selected target at
    each site, including the distinction between an absent and an unlabelled site. -/
theorem finish_sites (h : Reads (Elaboration.finish row) q f z) (k : Sites.Key) :
    f.exprs[k]?.map ExprInfo.call = row.exprs[k]?.map Prod.snd := by
  unfold Elaboration.finish at h
  obtain ⟨_,_,_,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,_,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,resolve,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,_,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,_,h⟩ := (reads_bind ..).mp h
  obtain ⟨_,_,fold,h⟩ := (reads_bind ..).mp h
  have targets := (Folding.targets (lifted fold) k).trans (Sites.resolved row resolve k)
  repeat' first
    | (rw [ViveProofs.Parser.reads_pure] at h; obtain ⟨rfl,_⟩ := h; exact targets)
    | pass_prefix h

def CallsCovered (f : CheckedFunction) :=
  ∀ (k : Sites.Key) n, f.exprs[k]?.map ExprInfo.call = some (some (.procedure n)) → n ∈ f.calls

theorem finish_covered (h : Reads (Elaboration.finish row) q f z) (before : RowCovered row) : CallsCovered f := by
  intro k n site
  rw [finish_sites h k] at site
  rw [(finish_row h).calls]
  cases original : row.exprs[k]? with
  | none => simp [original] at site
  | some pair =>
    obtain ⟨v,target⟩ := pair
    have : target = some (.procedure n) := by simpa [original] using site
    subst target
    exact before _ _ _ original

end ViveProofs.Effects.Generation
