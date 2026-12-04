-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Worker
import ViveProofs.Libraries.Resident.KeySort.Direction.Worker

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

open Stable (Indices)
open KeySort (Rows)
open KeySort.Direction (Class)

structure Plan where
  tag : Class
  indices : Indices

namespace Plan

def value (plan : Plan) := Value.record [.word plan.tag.word,.owner plan.indices.id_ plan.indices.table]

def index (plan : Plan) (n : Nat) :=
  match plan.tag with
  | .forward => Stable.NaturalRun.position 0 n false
  | .reverse => Stable.NaturalRun.position 0 n true
  | .mixed => plan.indices.map

def space (plan : Plan) (n : Nat) := plan.tag = .mixed → n ≤ plan.indices.size

def retire (plan : Plan) (m : Memory) := Stable.Scratch.retire plan.indices m

theorem release (plan : Plan) : Reference.release plan.value m = plan.retire m := by
  simp [value,Reference.release,retire,Stable.Scratch.retire,Indices.size]

structure Ready (v : Rows) (plan : Plan) : Prop where
  sorted : Stable.Run v.positions (plan.index v.n) 0 v.n
  fits : plan.space v.n

def full (m : Memory) (c : Class) : Plan := ⟨c,Stable.Scratch.fresh m 0⟩

def mixed (i : Indices) : Plan := ⟨.mixed,i⟩

inductive Calculation (v : Rows) (pol : RunPolicy) (m : Memory) : Option Plan → Memory → Prop where
  | forward (dir : KeySort.Direction.Matches v .forward) :
      Calculation v pol m (some (full m .forward)) (KeySort.Planning.identity m)
  | reverse (dir : KeySort.Direction.Matches v .reverse) :
      Calculation v pol m (some (full m .reverse)) (KeySort.Planning.identity m)
  | merge (dir : KeySort.Direction.Matches v .mixed) (post : KeySort.Planning.Answer v pol m idx after) :
      Calculation v pol m (idx.map mixed) after

theorem Calculation.sorted (h : Calculation v pol m plan after) : ∀ p, plan = some p → Ready v p := by
  cases h with
  | forward dir =>
    rintro _ ⟨⟩
    exact ⟨Stable.NaturalRun.order dir,fun e => by cases e⟩
  | reverse dir =>
    rintro _ ⟨⟩
    exact ⟨Stable.NaturalRun.order dir.2,fun e => by cases e⟩
  | @merge idx _ _ post =>
    cases idx with
    | none => intro _ no; cases no
    | some indices =>
      intro p e
      replace e : mixed indices = p := Option.some.inj e
      subst p
      exact ⟨post.sorted _ rfl,fun _ => Nat.le_of_eq post.reserved.size.symm⟩

theorem Calculation.storage (h : Calculation v pol m plan after) :
    after.held = m.held + ((plan.map (·.indices.size)).getD 0) := by
  cases h with
  | forward | reverse => simp [KeySort.Planning.identity,full]
  | @merge idx _ _ post =>
    cases idx with
    | none => simpa using post.reserved.capacity
    | some a => simpa [mixed,post.reserved.size] using post.reserved.capacity

theorem Calculation.success (h : Calculation v pol m plan after) :
    plan.isSome = true ↔ ¬KeySort.Direction.Matches v .mixed ∨ KeySort.Planning.enabled pol m v.n := by
  cases h with
  | forward dir => exact ⟨fun _ => .inl (fun m => m.1 dir),fun _ => rfl⟩
  | reverse dir => exact ⟨fun _ => .inl (fun m => m.2 dir.2),fun _ => rfl⟩
  | merge dir post => simpa [dir] using post.reserved.accepted

end Plan

end ViveProofs.Libraries.Resident.Cached
