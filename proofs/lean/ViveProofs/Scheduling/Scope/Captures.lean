-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Tail

namespace ViveProofs.Scheduling.Scope
open Vive.Surface Vive.Surface.Concurrency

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
