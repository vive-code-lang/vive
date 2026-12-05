-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Cache.Interface

/-! A genuine cache supplies exactly the same typed workers to the
    remaining package checks. Normalize only the performance observation
    on each row. All later validation and its diagnostics see the same
    checked graph, contracts and inferred requirements. -/
namespace ViveProofs.Cost.Cache

open Vive.Core Admission
open Vive.Compiler.Package (packageMemo)

def SourceContext.memo (c : SourceContext) (prev : Archive) (f : Refine) :=
  packageMemo c.identity (savedRows prev c.memoRecords c.program.records) f

def ValidAt (ctx : SourceContext) (prev : Archive) :=
  ∀ b, bindBodies ctx.program false ctx.env (some (packageMemo ctx.identity {} plain)) = .ok b →
    Authentic (b.batch ctx.env) b.locals (savedRows prev ctx.memoRecords ctx.program.records)

theorem Eligible.valid (h : Eligible r prev) (ctx : r.context = .ok s) : ValidAt s prev := by
  intro b bound
  have job : r.prepare = .ok {identity := s.identity,program := s.program,env := s.env,bound := b,memoRecords := s.memoRecords} := by
    rw [prepared,ctx]
    change (bindBodies s.program false s.env (some (packageMemo s.identity {} plain))).bind _ = _
    rw [bound]; rfl
  exact h _ job

theorem History.valid (h : History r prev) (ctx : r.context = .ok s) : ValidAt s prev := h.eligible.valid ctx

theorem follow {x y : Result α} {f g : α → Result β} {see : α → γ} (before : x.map see = y.map see)
    (action : ∀ a b, see a = see b → f a = g b) : (x >>= f) = (y >>= g) := by
  cases x <;> cases y
  · cases Except.error.inj before; rfl
  · contradiction
  · contradiction
  · exact action _ _ (Except.ok.inj before)

theorem map_bind {x : Result α} {f : α → Result β} {g : β → γ} :
    (x >>= f).map g = (x >>= fun v => (f v).map g) := by cases x <;> rfl

def mark (s : Prepared) := {s with rows := s.rows.map report}

private theorem checked_bound {b : BoundBodies} (h : Authentic (b.batch env) b.locals saved) :
    (b.check env (some (packageMemo identity saved f)) {}).map mark =
      (b.check env (some (packageMemo identity {} f)) {}).map mark := by
  unfold BoundBodies.check
  rw [map_bind,map_bind]
  apply follow (checked h)
  rintro ⟨workers,rows⟩ ⟨qs,other⟩ eq
  obtain ⟨rfl,same⟩ := Prod.mk.inj eq
  change rows.map report = other.map report at same
  simp only [pure,Except.pure,Except.map,mark,Option.isSome_some,same]

theorem common {x : Result α} {f g : α → Result β} {see : β → γ}
    (same : ∀ a, x = .ok a → (f a).map see = (g a).map see) :
    (x >>= f).map see = (x >>= g).map see := by
  cases x with
  | error _ => rfl
  | ok a => exact same a rfl

theorem staged (h : ValidAt ctx prev) (f : Refine) :
    (prepareBindings ctx.program false ctx.env (some (ctx.memo prev f)) {}).map mark =
      (prepareBindings ctx.program false ctx.env (some (ctx.memo [] f)) {}).map mark := by
  unfold prepareBindings SourceContext.memo
  simp only [memo_nil]
  rw [binds _ _ _ (savedRows prev ctx.memoRecords ctx.program.records) f,binds _ _ _ {} f]
  exact common fun b ok => checked_bound (h b ok)

def unmarked (s : Snapshot) := {s with rows := s.rows.map report}

def SourceContext.check (ctx : SourceContext) (previous : Archive) (f : Refine) :=
  checkPackage ctx.program ctx.env (ctx.memo previous f)

theorem snapshot (h : ValidAt ctx prev) (f : Refine) :
    (ctx.check prev f).map unmarked = (ctx.check [] f).map unmarked := by
  unfold SourceContext.check checkPackage checkBindings
  rw [map_bind,map_bind]
  apply follow (staged h f)
  rintro ⟨scope,methods,checked,sources,project,rs,slices⟩ ⟨_,_,_,_,_,ts,_⟩ eq
  simp only [mark,Prepared.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rows,rfl⟩ := eq
  have done (s : Snapshot) : (pure s : Result Snapshot).map unmarked = pure (unmarked s) := rfl
  cases route : checked.methods.preparesInstances || checked.needsLogicalInstances <;>
    simp only [route, Bool.false_eq_true, if_true, if_false, map_bind, done, unmarked, rows]

/-- An actual checking snapshot, encompassing all package admission
    stages, is independent of the cache's prior hits and evictions. -/
theorem History.snapshot (h : History r prev) (base : r.context = .ok ctx) (f : Refine) :
    (ctx.check prev f).map unmarked = (ctx.check [] f).map unmarked :=
  Cache.snapshot (h.valid base) f

end ViveProofs.Cost.Cache
