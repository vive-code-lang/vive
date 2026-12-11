-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Positions
import ViveProofs.Effects.Package.Allocation.Outputs

/-! Reusing a home preserves its position and its declared
    carrier. A fresh lane points to a newly appended output formal. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package.Plan (Both ResultSlots Output Lane Home allocate reusable outputLane reserveOutput)
open Vive.Surface.Layout (carrier carrierCount)
open Vive.Source (Formal)

/-- The complete output formal at a physical position in the issued frame. -/
def Actual (s : Slots) (carrier : String) (l : Lane) :=
  s.formals[l.index]? = some ⟨l.name, some carrier, false, .place, none⟩

def Retained (s t : Slots) :=
  ∀ (i : Nat) (f : Formal), s.formals[i]? = some f → t.formals[i]? = some f

theorem Retained.refl (s) : Retained s s := fun _ _ h => h

theorem Retained.then_ (before : Retained s t) (after : Retained t u) : Retained s u :=
  fun i f h => after i f (before i f h)

theorem Actual.kept (h : Actual s c l) (kept : Retained s t) : Actual t c l := kept _ _ h

theorem allocated_at (r : ResultSlots) (name c) :
    Retained r.slots (allocate r name c).1.slots ∧ Actual (allocate r name c).1.slots c (allocate r name c).2 := by
  constructor
  · intro i f hit
    obtain ⟨size,val⟩ := Array.getElem?_eq_some_iff.mp hit
    change (r.slots.formals.push _)[i]? = some f
    rw [Array.getElem?_push_lt size, val]
  · exact Array.getElem?_push_eq

structure Addressed (e : TypeEnv) (s : Slots) (out : Output) : Prop where
  width : out.lanes.size = carrierCount e out.type
  lanes : ∀ l ∈ out.lanes, Actual s (carrier e out.type) l

theorem Addressed.kept (h : Addressed e s o) (r : Retained s t) : Addressed e t o :=
  ⟨h.width,fun l m => (h.lanes l m).kept r⟩

structure Stock (e : TypeEnv) (p : Both) : Prop where
  homes : ∀ (k : String) (h : Home), p.homes[k]? = some h → Actual p.result.slots (carrier e h.type) h.position
  assigned : ∀ (k : String) (o : Output), p.assigned[k]? = some o → Addressed e p.result.slots o

theorem Stock.empty (s) : Stock e {result := {slots := s}} := by
  constructor <;> simp

theorem Stock.recycled (h : Stock e p) (ok : reusable p fields name t = some pos) :
    Actual p.result.slots (carrier e t) pos := by
  obtain ⟨old,hit,ty,_,rfl⟩ := reuse_iff.mp ok
  rw [← beq_iff_eq.mp ty]
  exact h.homes _ _ hit

def hold (p : Both) (r : ResultSlots) (name key : String) (t : Ty) (l : Lane) : Both :=
  {p with result := r, homes := p.homes.insert key ⟨name,t,l⟩}

theorem Stock.hold (h : Stock e p) (r : ResultSlots) (more : Retained p.result.slots r.slots)
    (hit : Actual r.slots (carrier e t) l) : Stock e (hold p r name key t l) := by
  constructor
  · intro k home at_
    simp only [Allocation.hold, Std.HashMap.getElem?_insert] at at_
    split at at_
    · cases at_; exact hit
    · exact (h.homes _ _ at_).kept more
  · intro k o at_
    exact (h.assigned k o at_).kept more

def send (e : TypeEnv) (fields : Std.HashMap String Ty) (name : String) (t : Ty) := outputLane fields name (carrier e t) t

structure Wire where
  yes : List String
  no : List String
  projections : List ExitProjection
  rows : List Vive.Compiler.Package.WordContract

def wire (r : ResultSlots) : Wire := ⟨r.yes.toList,r.no.toList,r.projections.toList,r.contracts.toList⟩

structure Booked (e : TypeEnv) (p : Both) (t : Ty) (ix : Nat) (next : Both × Array Lane) : Prop where
  stock : Stock e next.1
  keeps : Retained p.result.slots next.1.result.slots
  pending : wire next.1.result = wire p.result
  assigned : next.1.assigned = p.assigned
  width : next.2.size = ix
  lanes : ∀ l ∈ next.2, Actual next.1.result.slots (carrier e t) l

private theorem Booked.more (h : Booked e p t n (q,xs)) (r : ResultSlots)
    (same : wire r = wire q.result) (keeps : Retained q.result.slots r.slots) (hit : Actual r.slots (carrier e t) l) :
    Booked e p t (n+1) (hold q r name k t l,xs.push l) := by
  refine ⟨h.stock.hold r keeps hit,h.keeps.then_ keeps,same.trans h.pending,h.assigned,?_,?_⟩
  · rw [Array.size_push, h.width]
  · intro x m
    rcases Array.mem_push.mp m with before|rfl
    · exact (h.lanes _ before).kept keeps
    · exact hit

theorem Booked.next (h : Booked e p t n a) : Booked e p t (n+1) (send e fields name t a i) := by
  obtain ⟨q,xs⟩ := a
  unfold send outputLane
  dsimp only
  cases ok : reusable q fields (lane name i) t with
  | some => exact h.more _ rfl (Retained.refl _) (h.stock.recycled ok)
  | none =>
    have issued := allocated_at q.result (lane name i) (carrier e t)
    exact h.more (allocate q.result (lane name i) (carrier e t)).1 rfl issued.1 issued.2

theorem Booked.run (h : Booked e p t n a) (xs : List Nat) :
    Booked e p t (n+xs.length) (xs.foldl (send e fields name t) a) := by
  induction xs generalizing n a with
  | nil => exact h
  | cons i is ih =>
    rw [List.foldl_cons,List.length_cons, Nat.add_comm is.length 1, ←Nat.add_assoc]
    exact ih h.next

end ViveProofs.Effects.Package.Allocation
