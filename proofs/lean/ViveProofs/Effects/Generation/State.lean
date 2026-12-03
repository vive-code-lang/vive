-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver
import ViveProofs.Effects.Generation.Flow

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

/-- Each resolved procedure annotation has a corresponding call edge. -/
def Covered (q : Problem) :=
  ∀ (site : Nat × Nat) (v : Var) (name : String),
    q.exprs[site]? = some (v, some (.procedure name)) → name ∈ q.calls

/-- Effects accumulate over a successful lexical traversal. -/
structure Change (q z : Problem) (scope : Prop) : Prop where
  task : z.task ↔ q.task ∨ scope
  calls : ∀ name ∈ q.calls, name ∈ z.calls
  covered : Covered q → Covered z

theorem Change.fixed (task : z.task = q.task) (calls : z.calls = q.calls) (exprs : z.exprs = q.exprs) :
    Change q z False :=
  ⟨by simp [task], by simp [calls], by simp [Covered, calls, exprs]⟩

theorem Change.refl (q : Problem) : Change q q False := .fixed rfl rfl rfl

theorem Change.then (a : Change q z p) (b : Change z u r) : Change q u (p ∨ r) :=
  ⟨by rw [b.task, a.task, or_assoc], fun n h => b.calls _ (a.calls n h), b.covered ∘ a.covered⟩

instance : Std.Refl (fun q z : Problem => Change q z False) := ⟨Change.refl⟩

instance : Trans (fun q z : Problem => Change q z False) (fun q z => Change q z False) (fun q z => Change q z False) :=
  ⟨fun a b => by simpa using a.then b⟩

abbrev Records (scope : Prop) (p : Solve α) := Relates (fun q z => Change q z scope) p

namespace Records

theorem success (h : Records e act) (ok : Reads act q x z) : Change q z e := Relates.success h ok

export Relates (pure get lift modify modifyGet map discard list_for array_for array_for' choose dependent)

theorem error {event} : Records event (atSite (α := α) s c msg) := by
  constructor
  intro _ _ _ h
  cases h

theorem combine {m : Solve α} {f : α → Solve β} (hm : Records p m) (hf : ∀ a, Records r (f a)) :
    Records (p ∨ r) (m >>= f) := by
  constructor
  intro q x z h
  obtain ⟨a,_,l,k⟩ := (reads_bind ..).mp h
  exact (hm.success l).then ((hf a).success k)

theorem before {m : Solve α} {f : α → Solve β} (hm : Records False m) (hf : ∀ a, Records r (f a)) :
    Records r (m >>= f) := by simpa using combine hm hf

theorem after {m : Solve α} {f : α → Solve β} (hm : Records p m) (hf : ∀ a, Records False (f a)) :
    Records p (m >>= f) := by simpa using combine hm hf

theorem reject {f : a → Solve β} : Records event (atSite s c msg >>= f) := by
  constructor
  intro _ _ _ h
  cases h

end Records

scoped macro "scope_step" : tactic => `(tactic|
  first
    | with_reducible apply Records.reject
    | exact Change.fixed rfl rfl rfl
    | flow_step Records.before)

scoped macro "preserves_scopes" : tactic => `(tactic| repeat' scope_step)

end ViveProofs.Effects.Generation
