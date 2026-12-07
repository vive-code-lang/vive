-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Capture

/-! Authentic same-input package caches. Publication supplies the
    provenance of every row. Subsequent builds may keep, reorder
    and evict entries and regenerate the cache arbitrarily often. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (Product packageMemo admit admissionProgram bindData imported coalesce)

structure Request where
  identity : String
  modules : List Vive.Source.Module
  dependencies : List Vive.Compiler.Package.Unit
  origins : Std.HashMap String String := {}
  hidden : Std.HashSet String := {}
  edits : Std.HashMap String (List Nat) := {}
  memoRecords : Option Vive.Compiler.Package.RecordTerms := none
  dataSymbols : List (String × Nat) := []

def Request.produce (r : Request) (previous : Archive) (f : Refine := plain) :=
  admit r.identity r.modules r.dependencies ⟨previous,r.memoRecords⟩ r.origins r.hidden f r.edits r.dataSymbols

structure Job where
  identity : String
  program : Program
  env : Imports
  bound : BoundBodies
  memoRecords : Option Vive.Compiler.Package.RecordTerms := none

def Request.prepare (r : Request) : Result Job := do
  let combined ← coalesce r.dependencies
  let (source,_) ← Vive.Frontend.packageDeclarations r.modules ([combined].flatMap (·.headers))
  let program := admissionProgram (bindData source.program r.dataSymbols) r.origins r.edits
  let env ← imported [combined]
  let bound ← bindBodies program false env (some (packageMemo r.identity {} plain))
  return ⟨r.identity,program,env,bound,r.memoRecords⟩

def Job.batch (j : Job) := j.bound.batch j.env
def Job.saved (j : Job) (cache : Archive) : Saved := savedRows cache j.memoRecords j.program.records
def Job.memo (j : Job) (cache : Archive) (f : Refine) := packageMemo j.identity (j.saved cache) f
def Job.check (j : Job) (cache : Archive) (f : Refine) := j.batch.check j.bound.locals (some (j.memo cache f)) {}

theorem binds (p env identity saved f) :
    bindBodies p false env (some (packageMemo identity saved f)) =
      bindBodies p false env (some (packageMemo identity {} plain)) := rfl

theorem binding (ok : Request.prepare r = .ok j) (prev f) :
    bindBodies j.program false j.env (some (j.memo prev f)) = .ok j.bound := by
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨b,got,ok⟩ := Result.bind_ok ok
  cases Except.ok.inj ok
  exact got

theorem unique (ok : Request.prepare r = .ok j) : (j.bound.locals.map Proc.name).Nodup :=
  distinct (binding ok [] plain)

theorem prepared_rows (ran : checkPackage p env memo = .ok s) :
    ∃ b, bindBodies p false env (some memo) = .ok b ∧ rows (b.batch env) b.locals memo = .ok s.rows := by
  obtain ⟨t,_,_,ready,rfl⟩ := prepared_output ran
  obtain ⟨b,bound,checked⟩ := Result.bind_ok ready
  obtain ⟨⟨procs,values⟩,works,computed⟩ := Result.bind_ok checked
  cases Except.ok.inj computed
  obtain ⟨xs,read_,eq⟩ := Result.bind_ok works
  cases (Prod.mk.inj (Except.ok.inj eq)).2
  exact ⟨b,bound,read_⟩

/-- The binding pass is identical for every choice of old rows.
    An accepted product saves only data from this pass's checked rows. -/
theorem written (done : Request.produce r prev f = .ok product) :
    ∃ j output, r.prepare = .ok j ∧ rows j.batch j.bound.locals (j.memo prev f) = .ok output ∧
      Written output product.cache := by
  obtain ⟨combined,merged,more⟩ := Result.bind_ok done
  obtain ⟨⟨source_,headers⟩,parsed,more⟩ := Result.bind_ok more
  obtain ⟨env,imports,more⟩ := Result.bind_ok more
  obtain ⟨s,safe,done⟩ := Result.bind_ok more
  obtain ⟨b,bound,values⟩ := prepared_rows safe
  let prog := admissionProgram (bindData source_.program r.dataSymbols) r.origins r.edits
  have recs : prog.records = source_.program.records :=
    (Packages.Publication.declarations source_.program r.dataSymbols r.origins r.edits).1
  rw [←recs] at values
  let j : Job := ⟨r.identity,prog,env,b,r.memoRecords⟩
  have ready : r.prepare = .ok j := by
    unfold Request.prepare
    rw [merged]; simp only [bind,Except.bind]
    rw [parsed]; simp only [imports]
    change (do let b ← bindBodies prog false env (some (packageMemo r.identity {} plain)); return Job.mk r.identity prog env b r.memoRecords) = _
    rw [binds] at bound
    rw [bound]; rfl
  obtain ⟨_,_,more⟩ := Result.bind_ok done
  obtain ⟨_,_,done⟩ := Result.bind_ok more
  cases done
  refine ⟨j,s.rows,ready,values,?_⟩
  intro pair mem
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp mem
  exact ⟨row,hr,rfl,rfl⟩

structure SameJob (a b : Job) : Prop where
  bound : a.bound = b.bound
  batch : a.batch = b.batch

private theorem SameJob.body (eq : SameJob a b) (loc : d ∈ a.bound.locals) :
    Diagnostics.Cache.body a.bound a.env d = Diagnostics.Cache.body b.bound b.env d := by
  have same := congrArg Bodies.resolved eq.batch
  change (a.bound.batch a.env).resolved = (b.bound.batch b.env).resolved at same
  rw [Diagnostics.Cache.resolved,Diagnostics.Cache.resolved,← congrArg BoundBodies.locals eq.bound] at same
  exact List.map_eq_map_iff.mp same d loc

private theorem SameJob.change (eq : SameJob a b) (c : Complete a.bound a.env prev) :
    Complete b.bound b.env prev := by
  intro pair mem
  obtain ⟨d,loc,q,ran,name,recorded⟩ := c pair mem
  change Recorded a.batch q _ at recorded
  rw [eq.batch] at recorded
  exact ⟨d,eq.bound ▸ loc,q,by rw [←eq.body loc]; exact ran,name,recorded⟩

def Carries (r q : Request) := ∀ job, q.prepare = .ok job → ∃ old, r.prepare = .ok old ∧ SameJob old job

def Eligible (r : Request) (prev : Archive) := ∀ j, r.prepare = .ok j → Authentic j.batch j.bound.locals (j.saved prev)

private theorem recorded (valid : Eligible r prev) (keep : Keeps f) (done : r.produce prev f = .ok product)
    (ready : r.prepare = .ok j) : Complete j.bound j.env product.cache := by
  obtain ⟨job,output,source_,run,save⟩ := written done
  cases Except.ok.inj (source_.symm.trans ready)
  exact Cache.complete (valid _ ready) keep run save

/-- Persistence replaces a delayed logical key with its printed bytes. -/
def onDisk (p : String × Vive.Compiler.Package.Previous) : String × Vive.Compiler.Package.Previous :=
  (p.1,⟨p.2.toSavedFrame,.stored p.2.key.encode⟩)

/-- The effective batch stays fixed. A successful run may replace the
    cache and entries may be retained in any order, including repeats. -/
inductive History : Request → Archive → Prop where
  | transport (before : History r prev) (same : Carries r q) : History q prev
  | empty : History r []
  | save (before : History r prev) : History r (prev.map onDisk)
  | certified (valid : Eligible r prev) (keeps : Keeps f) (ok : r.produce prev f = .ok product) : History r product.cache
  | publish (before : History r prev) (keeps : Keeps f) (ok : r.produce prev f = .ok product) : History r product.cache
  | retain (before : History r prev) (sub : ∀ pair ∈ kept, pair ∈ prev) : History r kept

theorem History.complete (h : History r prev) (ready : r.prepare = .ok j) : Complete j.bound j.env prev := by
  induction h generalizing j with
  | transport _ same ih =>
    obtain ⟨prior,init,eq⟩ := same j ready
    exact eq.change (ih init)
  | empty => simp [Complete]
  | save _ ih =>
    intro pair hit
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp hit
    exact ih ready x seen
  | retain _ sub ih => exact (ih ready).subset sub
  | certified val keep ok => exact recorded val keep ok ready
  | publish _ keep done ih => exact recorded (fun _ h => (ih h).authentic (unique h)) keep done ready

theorem History.authentic (h : History r prev) (ready : r.prepare = .ok j) :
    Authentic j.batch j.bound.locals (j.saved prev) := (h.complete ready).authentic (unique ready)

theorem History.eligible (h : History r prev) : Eligible r prev := fun _ ok => h.authentic ok

theorem History.transparency (h : History r prev) (ready : r.prepare = .ok j) :
    (j.check prev f).map observed = (j.check [] f).map observed := by
  simp only [Job.check,Job.memo,Job.saved,memo_nil]
  exact checked (h.authentic ready)

/-- Compare any two genuine cache histories for the actual local body
    admission phase. Success gives the same procedures in declaration
    order and equal procedure rows, and rejection gives identical text. -/
theorem independent (a : History r xs) (b : History r ys) (ready : r.prepare = .ok job) :
    (job.check xs plain).map observed = (job.check ys plain).map observed :=
  (a.transparency ready).trans (b.transparency ready).symm

/-- A cold production success suffices to recover the batch, its
    success and all observations after arbitrary subsequent reuse. -/
theorem repeatable (cold_ : Request.produce r [] plain = .ok product) :
    ∃ j records, r.prepare = .ok j ∧ j.check [] plain = .ok records ∧
      ∀ prev, History r prev → (j.check prev plain).map observed = .ok (observed records) := by
  obtain ⟨j,xs,init,done,_⟩ := written cold_
  have ok : j.check [] plain = .ok (assemble xs) := by
    change (rows j.batch j.bound.locals (j.memo [] plain)).bind (fun rs => .ok (assemble rs)) = _
    rw [done]
    rfl
  exact ⟨j,_,init,ok,fun prev history => by rw [independent history .empty init,ok]; rfl⟩

end ViveProofs.Cost.Cache
