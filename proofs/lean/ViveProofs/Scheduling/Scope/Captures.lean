-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Tail

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

/-- A traversal keeps evidence from earlier visits as its
    accumulator grows. -/
theorem accumulates {xs : Array α} {step : α → β → Except String (ForInStep β)}
    {claim : α → β → Prop} {grow : β → β → Prop} (ok : forIn xs start step = .ok last)
    (refl : ∀ a, grow a a) (trans : ∀ {a b c}, grow a b → grow b c → grow a c)
    (weaken : ∀ {x a b}, claim x a → grow a b → claim x b)
    (take : ∀ x a out, step x a = .ok out → ∃ b, out = .yield b ∧ grow a b ∧ claim x b) :
    grow start last ∧ ∀ x ∈ xs, claim x last := by
  rw [← Array.forIn_toList] at ok
  simp only [← Array.mem_toList_iff]
  generalize xs.toList = items at *
  induction items generalizing start with
  | nil => cases ok; exact ⟨refl _,by simp⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨_,one,more⟩ := Vive.Core.Result.bind_ok ok
    obtain ⟨_,rfl,inc,first⟩ := take _ _ _ one
    obtain ⟨rest,each⟩ := ih more
    exact ⟨trans inc rest,List.forall_mem_cons.mpr ⟨weaken first rest,each⟩⟩

theorem every {xs : Array α} {step : α → β → Except String (ForInStep β)} {P : α → Prop}
    (ok : forIn xs start step = .ok last)
    (keep : ∀ x s b, step x s = .ok b → (∃ t, b = .yield t) ∧ P x) :
    ∀ x ∈ xs, P x := by
  refine (accumulates (claim := fun x _ => P x) (grow := fun _ _ => True) ok
    (fun _ => trivial) (fun _ _ => trivial) (fun h _ => h) ?_).2
  intro x s b ran
  obtain ⟨⟨t,rfl⟩,valid⟩ := keep x s b ran
  exact ⟨t,rfl,trivial,valid⟩

abbrev each (xs : Array α) (f : α → Except String Unit) : Except String Unit :=
  forIn xs () fun x _ => do
    f x
    return .yield ()

theorem each_iff : each xs f = .ok () ↔ ∀ x ∈ xs, f x = .ok () := by
  unfold each
  rw [← Array.forIn_toList]
  simp only [← Array.mem_toList_iff]
  generalize xs.toList = items
  induction items with
  | nil => simp; rfl
  | cons x rest ih =>
    rw [List.forIn_cons]
    cases h : f x <;> simp [bind,Except.bind,pure,Except.pure,h] at *
    exact ih

/-- Grammar of a single task capture. A window is considered only
    when the worker group has the shape of a partition. -/
def Capture (partitioned : Bool) : Expr → Prop
  | .name _ | .literal .. | .boolean .. => True
  | .window .. => partitioned = true
  | _ => False

def Direct (partitioned : Bool) : Expr → Prop
  | .call _ args => ∀ e ∈ args, Capture partitioned e
  | _ => False

theorem capture_iff : checkCapture path p e = .ok () ↔ Capture p e := by
  cases e <;> cases p <;> simp [checkCapture,Capture,failAt,pure,Except.pure]

theorem direct_iff : checkCall path e p = .ok () ↔ Direct p e := by
  unfold checkCall Direct
  split
  · rename_i name args
    change (each args (checkCapture path p) >>= pure) = .ok () ↔ _
    rw [bind_pure,each_iff]
    simp only [capture_iff]
  · simp [failAt]

end ViveProofs.Scheduling.Scope
