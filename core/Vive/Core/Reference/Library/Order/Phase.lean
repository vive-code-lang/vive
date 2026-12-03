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
theorem used (h : admissible q d r) (i : ArgName) (u : q.uses i) : d.contains (r.arg i) := by
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2 (u.resolve_left (fun h => h rfl))

inductive Route where | pass (a b : Bool) | reject (i : ArgName) (k : Status)
  deriving DecidableEq

def Route.good : Route → Bool | .pass .. => true | .reject .. => false
def route (q : Operation) (d : Domain) (r : Request) :=
  if d.status r.x ≠ .pass then Route.reject .x (d.status r.x) else
  if d.status r.y ≠ .pass then .reject .y (d.status r.y) else
  if q = .within ∧ d.status r.z ≠ .pass then .reject .z (d.status r.z) else
  .pass (test q d r) (upper d r)

structure Rejected (q : Operation) (d : Domain) (r : Request) (i : ArgName) (k : Status) : Prop where
  named : q.uses i
  failed : k ≠ .pass
  value : d.status (r.arg i) = k
  before : ∀ j : ArgName, j.idx < i.idx → d.status (r.arg j) = .pass

theorem Rejected.denied (h : Rejected q d r i k) : ¬admissible q d r := fun ok =>
  h.failed (h.value.symm.trans ((d.passes _).mp (used ok i h.named)))

def Holds (q : Operation) (d : Domain) (r : Request) : Route → Prop
  | .pass a b => admissible q d r ∧ test q d r = a ∧ upper d r = b
  | .reject i k => Rejected q d r i k
theorem holds (q : Operation) (d : Domain) (r : Request) : Holds q d r (route q d r) := by
  unfold route
  by_cases a : d.status r.x ≠ .pass
  · rw [if_pos a]; exact ⟨.inl (by decide),a,rfl,fun _ lt => by simp [ArgName.idx] at lt⟩
  rw [if_neg a]
  have a := Classical.byContradiction a
  by_cases b : d.status r.y ≠ .pass
  · rw [if_pos b]
    refine ⟨.inl (by decide),b,rfl,?_⟩
    intro j lt; cases j <;> first | exact a | simp [ArgName.idx] at lt
  rw [if_neg b]
  have b := Classical.byContradiction b
  split
  · rename_i c
    refine ⟨.inr c.1,c.2,rfl,?_⟩
    intro j lt; cases j <;> first | exact a | exact b | simp [ArgName.idx] at lt
  · rename_i c
    refine ⟨⟨(d.passes _).mpr a,(d.passes _).mpr b,?_⟩,rfl,rfl⟩
    intro e; apply (d.passes _).mpr; exact Classical.byContradiction (fun h => c ⟨e,h⟩)

def all : List Route := [.pass false false,.pass true false,.pass false true,.pass true true] ++
  [ArgName.x,.y,.z].flatMap fun i => [.reject i .low,.reject i .pass,.reject i .high]
theorem cover (s : Route) : s ∈ all := by rcases s with ⟨_ | _,_ | _⟩ | ⟨_ | _ | _,_ | _ | _⟩ <;> decide

def possible (q : Operation) (d : Domain) : Route → Bool
  | .pass .. => true
  | .reject i k => decide (q.uses i ∧ d.possible k ∧ k ≠ .pass)
theorem eligible (h : Holds q d r s) : possible q d s := by
  cases s
  · rfl
  · rename_i i k
    have p : d.possible k := by rw [←h.value]; exact d.valid_status _
    change decide (q.uses i ∧ d.possible k ∧ k ≠ .pass) = true
    exact decide_eq_true ⟨h.named,p,h.failed⟩

def cases_ (q : Operation) (d : Domain) := all.filter (possible q d)
abbrev Case (q d) := {s // s ∈ cases_ q d}
def classify (q : Operation) (d : Domain) (r : Request) : Case q d :=
  ⟨route q d r,List.mem_filter.mpr ⟨cover _,eligible (holds q d r)⟩⟩
abbrev Input (s : Case q d) := Sample (classify q d) s
theorem path (s : Case q d) (x : Input s) : Holds q d x.val s.val := by
  rw [←congrArg Subtype.val x.property]; exact holds ..

def seen (i : ArgName) : Route → Option Status
  | .pass .. => some .pass
  | .reject j k => if i.idx < j.idx then some .pass else if i=j then some k else none
theorem testOf (h : Holds q d r s) (u : q.uses i) (e : seen i s = some k) : d.status (r.arg i) = k := by
  cases s
  · cases e
    exact (d.passes _).mp (used h.1 i u)
  · simp only [seen] at e
    split at e
    · cases e; exact h.before i (by assumption)
    · split at e
      · rename_i eq
        cases eq; cases e; exact h.value
      · contradiction

end Vive.Core.Reference.Library.Order
