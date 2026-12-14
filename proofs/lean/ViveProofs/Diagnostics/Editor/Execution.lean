-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

/-! Successful return of an IO action and its exact earlier component results. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

/-- The logical IO action returned a value between these two states.
    File reads and protocol writes remain external operations. -/
def Returned (action : IO α) (initial : IO.RealWorld) (result : α) (final_ : IO.RealWorld) :=
  action initial = .ok result final_

def State.Raised (x : IO α) (u : IO.RealWorld) (e : IO.Error) (v : IO.RealWorld) := x u = .error e v

namespace Returned

@[simp] theorem proceed (v : α) (f : α → IO β) : (pure v >>= f) = f v := rfl

@[simp] theorem abort (e : IO.Error) (f : α → IO β) : ((throw e : IO α) >>= f) = throw e := rfl

theorem then_ {get : IO α} {next : α → IO β} :
    Returned (get >>= next) start value stop ↔ ∃ x middle, Returned get start x middle ∧ Returned (next x) middle value stop := by
  change EStateM.bind get next start = .ok value stop ↔ _
  cases h : get start <;> simp [Returned,h,EStateM.bind,and_assoc,exists_and_left]

@[simp] theorem given {x : α} : Returned (pure x) start value stop ↔ x = value ∧ start = stop := by
  change EStateM.Result.ok x start = .ok value stop ↔ _
  simp

@[simp] theorem lifted {e : Except String α} : Returned (IO.ofExcept e) start value stop ↔ e = .ok value ∧ start = stop := by
  cases e with
  | ok x => exact given.trans (by simp)
  | error e => constructor <;> intro bad
               · contradiction
               · cases bad.1

theorem before {input : Except String α} {next : α → IO β} :
    Returned (IO.ofExcept input >>= next) start value stop ↔
      ∃ x, input = .ok x ∧ Returned (next x) start value stop := by
  simp [then_,lifted,and_assoc]

theorem impossible {e : IO.Error} : ¬ Returned (throw e) start value stop := by intro bad; contradiction

theorem caught {run : IO α} {handle : IO.Error → IO α} (ok : Returned (tryCatch run handle) u value v) :
    Returned run u value v ∨ ∃ e t, Returned (handle e) t value v := by
  change EStateM.tryCatch run handle u = .ok value v at ok
  unfold EStateM.tryCatch at ok
  cases got : run u <;> rw [got] at ok
  · exact .inl (got.trans ok)
  · exact .inr ⟨_,_,ok⟩

/-- Track the IO state returned with the accumulator, including on an early exit. -/
theorem loop_world {f : α → σ → IO (ForInStep σ)} {xs : List α} (done : Returned (forIn xs init f) start out stop)
    (P : σ → IO.RealWorld → Prop) (seed : P init start)
    (step : ∀ x ∈ xs, ∀ prev u move v, P prev u → Returned (f x prev) u move v →
      match move with | .done s | .yield s => P s v) : P out stop := by
  induction xs generalizing start init with
  | nil => obtain ⟨rfl,rfl⟩ := given.mp done; exact seed
  | cons a xs ih =>
    rw [List.forIn_cons] at done
    obtain ⟨move,_,run,done⟩ := then_.mp done
    have valid := step a List.mem_cons_self _ _ _ _ seed run
    cases move with
    | done x => obtain ⟨rfl,rfl⟩ := given.mp done; exact valid
    | yield x => exact ih done valid (fun x mem => step x (List.mem_cons_of_mem _ mem))

theorem loop_mem {f : α → σ → IO (ForInStep σ)} {xs : List α} (done : Returned (forIn xs init f) start out stop)
    (P : σ → Prop) (seed : P init)
    (step : ∀ x ∈ xs, ∀ prev u move v, P prev → Returned (f x prev) u move v →
      match move with | .done s | .yield s => P s) : P out :=
  loop_world done (fun state _ => P state) seed step

theorem loop {f : α → σ → IO (ForInStep σ)} {xs : List α} (done : Returned (forIn xs init f) start out stop)
    (P : σ → Prop) (seed : P init)
    (step : ∀ x prev u move v, P prev → Returned (f x prev) u move v →
      match move with | .done s | .yield s => P s) : P out :=
  loop_mem done P seed (fun x _ => step x)

end Returned

end ViveProofs.Diagnostics.Editor
