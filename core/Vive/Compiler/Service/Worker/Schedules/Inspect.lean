-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Starting.Execution
import Vive.Compiler.Service.Worker.Schedules.Options

/-!
# Certifying a state predicate across every startup and order

The usual finite frontier is checked at effect granularity. The
option splitter covers all possible launch configurations, and
the frontier contains every productive lane and creation result.
-/
namespace Vive.Compiler.Service.Worker.Schedules

open C.Service.Body (Definitions)
open C.Service.Body.Scheduling (Goal Examined examine)
open Runtime.Service (RunOptions)

def Inspected (defs : Definitions) (main : C.Service.Wrapper) (want : Goal) :=
  ∀ cfg, ∃ k, Examined defs cfg main want k .effect .either

open C.Service.Body.Scheduling in
theorem Inspected.reached (h : Inspected defs main goal)
    (run : Starting.run defs cfg main pick n = some s) : goal.always s := by
  obtain ⟨_,ok⟩ := h cfg
  obtain ⟨_,got,seen⟩ := ok.throughout (packed ∘ pick) n
  rw [←Starting.encoded] at run
  cases Option.some.inj (got.symm.trans run)
  exact seen.invariant

private def probes (defs : Definitions) (main : C.Service.Wrapper) (goal : Goal) (fuel : Nat) :
    Launch.Profiles {} (fun cfg => examine defs cfg main goal fuel .effect .either) [] :=
  examineWith .either defs main goal fuel .effect {} (fun scope v _ seen => Launch.Profiles.single scope v seen) []

/-- Every launch completes the specified search within the supplied depth. -/
def Within (defs : Definitions) (main : C.Service.Wrapper) (goal : Goal) (fuel : Nat) :=
  ∀ cfg, (examine defs cfg main goal fuel .effect .either).isSome

def decideWithin (runs : Launch.Profiles {} (fun cfg => examine defs cfg main goal fuel .effect .either) []) :
    Decidable (Within defs main goal fuel) :=
  if h : runs.values.all (·.2.isSome) then
    .isTrue (fun cfg => by
      obtain ⟨r,mem,eq⟩ := runs.complete cfg
      rw [eq]; exact List.all_eq_true.mp h r mem)
  else
    .isFalse (fun passed => h (List.all_eq_true.mpr fun r mem => by
      rw [←runs.sampled mem]; exact passed _))

instance : Decidable (Within defs main goal fuel) := decideWithin (probes defs main goal fuel)

theorem Within.inspected (h : Within defs main goal fuel) : Inspected defs main goal := fun cfg => by
  obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp (h cfg)
  exact ⟨k,C.Service.Body.Scheduling.examined hit⟩

def both (a b : Goal) : Goal :=
  ⟨fun s => a.finish s && b.finish s,fun s => a.always s && b.always s⟩

theorem both.left {a b c : Goal} (ok : a.Relaxes b) : a.Relaxes (both b c) :=
  ⟨fun _ h => ok.1 _ (Bool.and_eq_true_iff.mp h).1,fun _ h => ok.2 _ (Bool.and_eq_true_iff.mp h).1⟩

theorem both.right {a b c : Goal} (ok : a.Relaxes c) : a.Relaxes (both b c) :=
  ⟨fun _ h => ok.1 _ (Bool.and_eq_true_iff.mp h).2,fun _ h => ok.2 _ (Bool.and_eq_true_iff.mp h).2⟩

private theorem Within.relax (yes : Within defs main goal fuel) (h : other.Relaxes goal) :
    Within defs main other fuel := fun cfg => by
  obtain ⟨k,hit⟩ := Option.isSome_iff_exists.mp (yes cfg)
  obtain ⟨a,start,ok⟩ := Option.bind_eq_some.mp hit
  simp only [examine,start,bind,Option.bind,h.search ok]
  rfl

private theorem Within.split (yes : Within defs main (both a b) fuel) :
    Within defs main a fuel ∧ Within defs main b fuel :=
  ⟨yes.relax (both.left (.refl a)),yes.relax (both.right (.refl b))⟩

/-- An inactive protocol already has its result. Active protocols share
    the finite frontier and retain independent success or failure. -/
inductive Inspection (defs : Definitions) (main : C.Service.Wrapper) (α : Type) where
  | ready (result : α)
  | pending (goal : Goal) (result : (fuel : Nat) → Decidable (Within defs main goal fuel) → α)

namespace Inspection
variable {defs : Definitions} {main : C.Service.Wrapper}

def request (goal : Goal) (accept : Inspected defs main goal → claim) : Inspection defs main (Option (PLift claim)) :=
  .pending goal fun _ answer => match answer with
    | .isTrue h => some ⟨accept h.inspected⟩
    | .isFalse _ => none

def run (query : Inspection defs main α) (fuel : Nat) : α :=
  match query with
  | .ready x => x
  | .pending _ answer => answer fuel inferInstance

/-- One successful traversal supplies both decisions at the same depth.
    On rejection, check separately so neither result masks the other. -/
def zip : Inspection defs main α → Inspection defs main β → Inspection defs main (α × β)
  | .ready x,.ready y => .ready (x,y)
  | .ready x,.pending b rhs => .pending b (fun n r => (x,rhs n r))
  | .pending a lhs,.ready y => .pending a (fun n l => (lhs n l,y))
  | .pending a lhs,.pending b rhs => .pending (both a b) fun n answer =>
    match answer with
    | .isTrue yes => (lhs n (.isTrue yes.split.1),rhs n (.isTrue yes.split.2))
    | .isFalse _ => (lhs n inferInstance,rhs n inferInstance)

theorem run_zip (a : Inspection defs main α) (b : Inspection defs main β) :
    (a.zip b).run n = (a.run n,b.run n) := by
  cases a <;> cases b <;> try rfl
  simp only [zip,run]
  split
  · congr 2 <;> exact Subsingleton.elim _ _
  · rfl

end Inspection
end Vive.Compiler.Service.Worker.Schedules
