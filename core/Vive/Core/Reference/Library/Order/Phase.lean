-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Order.Model

/-! Only the first failed range check affects a rejected call.
    Enumerate that check or the final predicate decisions, omitting
    impossible failures at the extremes of the representation. -/
namespace Vive.Core.Reference.Library.Order

open Adapter
def ArgName.idx : ArgName → Nat | .x => 0 | .y => 1 | .z => 2
def Operation.uses (q : Operation) (i : ArgName) := i ≠ .z ∨ q = .within
instance (q : Operation) (i) : Decidable (q.uses i) := inferInstanceAs (Decidable (_ ∨ _))
inductive Route where | pass (a b : Bool) | reject (i : ArgName) (k : Status)
  deriving DecidableEq

def Route.good : Route → Bool | .pass .. => true | .reject .. => false
def route (q : Operation) (d : Domain) (r : Request) :=
  if d.status r.x ≠ .pass then Route.reject .x (d.status r.x) else
  if d.status r.y ≠ .pass then .reject .y (d.status r.y) else
  if q = .within ∧ d.status r.z ≠ .pass then .reject .z (d.status r.z) else
  .pass (test q d r) (upper q d r)

def all : List Route := [.pass false false,.pass true false,.pass false true,.pass true true] ++
  [ArgName.x,.y,.z].flatMap fun i => [.reject i .low,.reject i .pass,.reject i .high]
theorem cover (s : Route) : s ∈ all := by rcases s with ⟨_ | _,_ | _⟩ | ⟨_ | _ | _,_ | _ | _⟩ <;> decide

def possible (q : Operation) (d : Domain) : Route → Bool
  | .pass _ b => decide (q = .within ∨ b = false)
  | .reject i k => decide (q.uses i ∧ d.possible k ∧ k ≠ .pass)
theorem eligible (q : Operation) (d : Domain) (r : Request) : possible q d (route q d r) := by
  unfold route
  (repeat' split) <;> simp_all [possible,Operation.uses,d.valid_status,upper]
  by_cases h : q = .within <;> simp_all

def cases_ (q : Operation) (d : Domain) := all.filter (possible q d)
abbrev Case (q d) := {s // s ∈ cases_ q d}
def classify (q : Operation) (d : Domain) (x : Arguments d) : Case q d :=
  ⟨route q d x.val,List.mem_filter.mpr ⟨cover _,eligible q d x.val⟩⟩
abbrev Input (s : Case q d) := Sample (classify q d) s
abbrev Input.request {s : Case q d} (x : Input s) : Request := x.val.val
theorem route_eq (s : Case q d) (x : Input s) : route q d x.request = s.val :=
  congrArg Subtype.val x.property

def Holds (q : Operation) (d : Domain) (r : Request) : Route → Prop
  | .pass a b => admissible q d r ∧ test q d r = a ∧ upper q d r = b
  | .reject .. => ¬admissible q d r
theorem path (s : Case q d) (x : Input s) : Holds q d x.request s.val := by
  rw [←route_eq s x]
  unfold route
  (repeat' split) <;> simp_all [Holds,admissible,Domain.passes]

def seen (i : ArgName) : Route → Option Status
  | .pass .. => some .pass
  | .reject j k => if i.idx < j.idx then some .pass else if i=j then some k else none
theorem testOf {s : Case q d} (x : Input s) (u : q.uses i) (e : seen i s.val = some k) :
    d.status (x.request.arg i) = k := by
  rw [←route_eq s x] at e
  unfold route at e
  (repeat' split at e) <;> cases i <;> simp_all [seen,ArgName.idx,Request.arg,Operation.uses]

end Vive.Core.Reference.Library.Order
