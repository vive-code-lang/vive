-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Sequence

/-! Recognize the typed word-edit protocol on the selected source procedure. Each candidate checks both comparison outcomes, both try-lock outcomes, each allocation refusal, and the complete frames at the lock and close retry points. Equality of these frames supports arbitrary finite repetitions. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference Interleaving
open Callback.Workers (Term)
open Core.Reference.Library.Adapter (Env)
open Segments (Clock span)
open Scheduler (World Activation)
variable {cfg : Config} {b : Bool} {x : Sample cfg b} {p : Core.Checked}
open Runtime (Installed driver)
variable {lib : Installed text} {e : Runtime.Choices}

variable {r : Ref p}
def slot (value : Option Term) : Field := (value.map field).getD .vacant

def reports (value : Option Term) : Option (Head p) → Bool
  | some (.returned ok slots) => decide (ok = value.isSome ∧ slots[0]? = some (field param) ∧ slots[1]? = some (slot value))
  | _ => false

def Returns (r : Ref p) (c : Config) (b : Bool) (k : PathKind) :=
  let v := symbol c b
  reports (v.answer k) (route r c b (messages v k))

abbrev repeats (r : Ref p) (c : Config) (b : Bool) := Repetition.Repeat (post c b) (some (start r c b).head)
instance : Decidable (repeats r c b pre msg) := by unfold repeats Repetition.Repeat; infer_instance

def Retries (r : Ref p) (c : Config) (b again : Bool) :=
  let v := symbol c b
  repeats r c b (create v (some v.id) ++ edits v again) (stale v) ∧ Returns r c b (.worked 0 again 0)
instance : Decidable (Retries r c b more) := by unfold Retries; infer_instance

def Plan (r : Ref p) (c : Config) :=
  Fresh r ∧ ∀ b : Bool, let v := symbol c b
    Returns r c b .exhausted ∧ Returns r c b .refused ∧
    repeats r c b (create v (some v.id)) (busy v v.one) ∧ ∀ flag, Retries r c b flag

instance : Decidable (Plan r c) := by unfold Plan; infer_instance

theorem Plan.valid (plan : Plan r c) (tag : Bool) (k : PathKind) : Returns r c tag k := by
  obtain ⟨early,mid,lock,loop⟩ := plan.2 tag
  cases k with
  | exhausted => exact early
  | refused => exact mid
  | worked m flag n =>
    let v := symbol c tag
    obtain ⟨last,ok⟩ := loop flag
    have eq : route r c tag (create v (some v.id) ++ List.replicate m (busy v v.one) ++ edits v flag ++ List.replicate n (stale v) ++ retire v flag) =
      route r c tag (create v (some v.id) ++ edits v flag ++ retire v flag) := Repetition.both lock last m n _
    unfold Returns messages
    change reports _ (route r c tag (create v (some v.id) ++ List.replicate m (busy v v.one) ++ edits v flag ++ List.replicate n (stale v) ++ retire v flag)) = true
    rw [eq]
    simpa [Returns,messages,Values.answer] using ok

def reference (p : Core.Checked) (name : String) : Option (Ref p) :=
  if hit : (p.findProc? name).isSome then some ⟨name,hit⟩ else none

end Vive.C.Sync.Lock.Typed
