-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder

/-! The straight-line index extends the same storage columns and head map in instruction order. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
abbrev Preds := Array (List Edge)
abbrev Column := Array (Nat × Definition)
abbrev Columns := Array Column
abbrev Group := MProd (Array Nat) Columns

def inlineBefore (code : Array Vive.Core.Instr) (preds : Preds) (pc : Nat) : Option Nat := do
  let [.from prev .success] := preds[pc]! | none
  if prev+1 != pc then none else
    let .step op .. := code[prev]! | none
    if op.canTakeFailure then none else some prev

theorem inline_before (h : inlineBefore code preds pc = some k) :
    k+1=pc ∧ preds[pc]! = [.from k .success] := by
  unfold inlineBefore at h
  split at h <;> try contradiction
  rename_i prev eq
  split at h <;> try contradiction
  rename_i same
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases Option.some.inj h
  exact ⟨by simpa using same,eq⟩

def appendWrite (prev : Nat) (columns : Columns) (item : Nat × Definition) :=
  columns.modify item.1 (·.push (prev,item.2))

def extend (prev : Nat) (writes : List (Nat × Definition)) (columns : Columns) :=
  writes.foldl (appendWrite prev) columns

def grow (code : Array Vive.Core.Instr) (preds : Preds) (effects : Array SiteEffects) (s : Group) (pc : Nat) : Group :=
  match inlineBefore code preds pc with
  | none => s
  | some prev => ⟨s.1.set! pc s.1[prev]!,extend prev effects[prev]!.success s.2⟩

def init (n width : Nat) : Group := ⟨Array.range n,Array.replicate width #[]⟩

def positions (n : Nat) := List.range' 1 (n-1)

private theorem fold (f : σ → Nat → σ) (s : σ) (step : Nat → σ → Id (ForInStep σ))
    (one : ∀ k a, step k a = .yield (f a k)) : forIn [1:n] s step = (positions n).foldl f s := by
  have same : step = fun k a => pure (.yield (f a k)) := funext fun k => funext (one k)
  rw [same,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  simp [positions,Std.Range.size]

private def grouped (cfg : CFG) : Group := ⟨cfg.heads,cfg.writes⟩

theorem index_eq (entry : Array Bool) (code : Array Vive.Core.Instr) (effects preds) :
    grouped (CFG.index entry code effects preds) =
      (positions code.size).foldl (grow code preds effects) (init code.size entry.size) := by
  simp only [CFG.index,grouped,Id.run,Id.bind_eq,Id.pure_eq]
  rw [fold (grow code preds effects)]
  · rfl
  intro pc state
  unfold grow inlineBefore
  split <;> try rfl
  rename_i prev prior
  by_cases same : prev+1 = pc <;> simp [same,prior,guard]
  split <;> try rfl
  rename_i op yes no hit
  cases can : op.canTakeFailure <;> simp [can,hit,extend] <;> rfl
  all_goals split <;> simp_all

end ViveProofs.Optimization.Naming
