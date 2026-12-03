-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Allocation

/-! Choose the required capacity with unbounded arithmetic. Reserve falls
    back to an exact request when doubling would overflow. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

inductive Operation where | room | reserve | reserveExact | shrinkTo | shrinkToFit
  deriving DecidableEq

def Operation.name : Operation → String
  | .room => "vector_room" | .reserve => "reserve" | .reserveExact => "reserve_exact"
  | .shrinkTo => "shrink_to" | .shrinkToFit => "shrink_to_fit"

def Operation.public : List Operation := [.reserve,.reserveExact,.shrinkTo,.shrinkToFit]

def Operation.arity : Operation → Arity
  | .room | .shrinkToFit => .zero | _ => .one

def required (r : Request) := r.vec.len + r.a.toNat

structure Tests where
  representable : Bool
  more : Bool
  canGrow : Bool
  tooSmall : Bool
  deriving DecidableEq

def Operation.tests (q : Operation) (r : Request) : Tests where
  representable := decide (required r < 2^64)
  more := if q = .room then decide (r.vec.cap ≤ r.vec.len) else decide (r.vec.cap < required r)
  canGrow := fits r.vec.cap
  tooSmall := decide (growth r.vec.cap < required r)

inductive Route where | reject | keep | geometric | exact | lower | compact
  deriving DecidableEq

def Operation.choose (t : Tests) : Operation → Route
  | .room => if !t.more then .keep else if t.canGrow then .geometric else .reject
  | .reserve => if !t.representable then .reject else if !t.more then .keep
    else if t.canGrow && !t.tooSmall then .geometric else .exact
  | .reserveExact => if t.representable then .exact else .reject
  | .shrinkTo => .lower
  | .shrinkToFit => .compact

def Operation.route (q : Operation) (r : Request) := q.choose (q.tests r)

def Route.run (r : Request) : Route → Outcome
  | .reject => stay r false | .keep => stay r true
  | .geometric => expand r (growth r.vec.cap) | .exact => expand r (required r)
  | .lower => shrink r r.a.toNat | .compact => shrink r 0

def Operation.result (q : Operation) (r : Request) := (q.route r).run r

variable {q : Operation} {r : Request}

theorem Operation.geom (h : q.route r = .geometric) : growth r.vec.cap < 2^64 := by
  apply Classical.byContradiction
  intro hn
  cases q <;> simp [route,choose,tests,fits,hn] at h <;> split at h <;> simp_all
  all_goals split at h <;> contradiction

theorem Operation.needed (h : q.route r = .exact) : required r < 2^64 := by
  apply Classical.byContradiction
  intro hn
  cases q <;> simp [route,choose,tests,hn] at h
  split at h <;> first | contradiction | split at h <;> contradiction

theorem Operation.preserves (q : Operation) (r : Request) : Preserves r (q.result r) := by
  unfold result
  cases e : q.route r
  · exact Preserves.stay ..
  · exact Preserves.stay ..
  · exact Preserves.expand r (geom e)
  · exact Preserves.expand r (needed e)
  · exact Preserves.shrink ..
  · exact Preserves.shrink ..

theorem roomy (h : (Operation.room.result r).ok = true) : r.vec.len < (Operation.room.result r).vec.cap := by
  obtain b := r.valid.bound
  simp only [Operation.result,Operation.route,Operation.choose,Operation.tests,↓reduceIte] at h ⊢
  by_cases full : r.vec.cap ≤ r.vec.len
  · by_cases can : fits r.vec.cap = true
    · simp [full,can,Route.run] at h ⊢
      rw [expands h]
      have big := larger r.vec.cap
      omega
    · simp [full,can,Route.run,stay] at h
  · simp [full,Route.run,stay]; omega

theorem reserved (h : (Operation.reserve.result r).ok = true) : required r ≤ (Operation.reserve.result r).vec.cap := by
  simp [Operation.result,Operation.route,Operation.choose,Operation.tests] at h ⊢
  split <;> rename_i possible
  · simp [possible,Route.run,stay] at h
  · split <;> rename_i haveEnough
    · exact haveEnough
    · split <;> rename_i can
      · simp [possible,haveEnough,can,Route.run] at h
        change required r ≤ (expand r _).vec.cap
        rw [expands h]; omega
      · simp [possible,haveEnough,can,Route.run] at h
        change required r ≤ (expand r _).vec.cap
        rw [expands h]; omega

def Operation.params (q : Operation) (v a : α) := if q.arity = .zero then #[v] else #[v,a]

def Operation.spec (q : Operation) (raw : Bool) (r : Request) : Call :=
  let o := q.result r
  let params v := q.params (some (Buffer.owner v)) (word r.a)
  if raw then ⟨params r.vec,r.mem,r.policy,0,o.ok,params o.vec,o.mem⟩
  else r.call q.arity (some o.vec) o.ok 0 o.mem 0

abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := Mutation q.arity (q.spec false) p proc
abbrev Worker (p : Checked) (proc : CheckedProc) (q : Operation) := Implementation (q.spec true) p proc

end Capacity

end Vive.Core.Reference.Library.WordVector
