-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Active

/-! Lift an active-frame simulation through Scheduler.visit. The same
    tick selects corresponding subtrees; a returned sibling leaves the
    other child eligible regardless of the tick. Faults propagate and
    a ready join restores both argument frames before resuming. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation World Task)

variable {σ τ : Type} {rel : σ → τ → Prop}

private theorem wrap (state : Advance p ns rel x y) (left right : Task → Task)
    (pair : ∀ a b, Tasks p ns a b → Tasks p ns (left a) (right b)) :
    Advance p ns rel (do let (a,u) ← x; return (left a,u)) (do let (b,v) ← y; return (right b,v)) := by
  apply state.bind
  rintro ⟨a,u⟩ ⟨b,v⟩ ⟨frames,host⟩
  exact ⟨pair a b frames,host⟩

theorem Tasks.visit (both : Tasks p ns left right) (worlds : rel w v)
    (steps : ∀ a b, Activations p ns a b → Advance p ns rel (first a w) (second b v)) :
    Advance p ns rel (Scheduler.visit first tick w left) (Scheduler.visit second tick v right) := by
  induction both generalizing tick with
  | active h => exact steps _ _ h
  | fault => exact ⟨.fault,worlds⟩
  | ret => exact ⟨.ret,worlds⟩
  | @joining a b s t l l' r r' cut parent joined left right il ir =>
    have useLeft := wrap (il (tick := tick/2))
      (fun x => .joining a s cut x r) (fun y => .joining b t cut y r')
      (fun _ _ h => .joining parent joined h right)
    have useRight := wrap (ir (tick := tick/2))
      (fun x => .joining a s cut l x) (fun y => .joining b t cut l' y)
      (fun _ _ h => .joining parent joined left h)
    rw [Scheduler.visit.eq_def,Scheduler.visit.eq_def]
    cases left <;> cases right <;> dsimp only
    all_goals first
      | exact ⟨.fault,worlds⟩
      | exact useLeft
      | exact useRight
      | (split <;> assumption)
      | (apply Results.shared; intro held
         rw [parent.slots,parent.banks,joined.left,joined.right]
         exact ⟨.active (parent.restart (joined.resume _ _) _ held _),worlds⟩)

theorem step (cert : Certificate p q root) (pair : Tasks p cert.scope a b) :
    Advance p cert.scope Eq (Scheduler.step p cfg policy tick w a) (Scheduler.step q cfg policy tick w b) :=
  pair.visit rfl (fun _ _ => active cert)

end Vive.Compiler.Correspondence.Scheduling
