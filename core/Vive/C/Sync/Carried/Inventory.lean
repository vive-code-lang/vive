-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Representation

/-! Invariant of all live backing allocations. Each shared descriptor identifies a single initialized element at a nonzero address, and distinct keys own disjoint allocations. This holds while a guard is outstanding because taking the value adjusts the private descriptor and preserves the stored previous bits. Unlock returns the guard’s original backing address and overwrites its element. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}

def backing (h : Heap α) (k : UInt64) := (h.shared k).map (·.payload)

structure Packed (h : Heap α) : Prop where
  live : ∀ k b, backing h k = some b → b = Lock.full b.data ∧ b.data ≠ 0 ∧ ∃ v, h.cells b.data = some (some v)
  unique : ∀ k l b c, k ≠ l → backing h k = some b → backing h l = some c → b.data ≠ c.data

def attached (s : Scenario) (x : Input α) (old : Buf) := s.role = .call .unlock → old = x.values.full

theorem Packed.live_ (p : Packed h) (has : h.shared k = some c) : ∃ v, h.cells c.payload.data = some (some v) :=
  (p.live k _ (by simp [backing,has])).2.2

theorem Packed.owns (p : Packed h) (has : h.shared k = some c) : Private h k c.payload.data :=
  fun l other diff eq => p.unique l k _ _ diff (by simp [backing,eq]) (by simp [backing,has])

theorem Packed.fresh (p : Packed h) (free : h.cells ptr = none) : Private h key ptr := by
  intro k cell _ got hp
  obtain ⟨_,mem⟩ := p.live_ got
  rw [hp,free] at mem
  cases mem

theorem Packed.exclusive (p : Packed h) (ok : s.ready e x h old) (follows : attached s x old) : Exclusive h x s := by
  intro active
  cases s <;> try contradiction
  case created => exact p.fresh ok.2.2.2.2
  case unlocked =>
    have eq := follows rfl
    subst old
    exact p.owns ok.2.1
  case closed => exact p.owns ok.2.1

theorem Packed.unchanged (p : Packed h) {g : Heap α} (same : backing g = backing h) (mem : g.cells = h.cells) : Packed g := by
  constructor
  · rw [same,mem]; exact p.live
  · rw [same]; exact p.unique

theorem Packed.replace (p : Packed h) (has : h.shared k = some ⟨n,o,b⟩) :
    Packed (h.exchange k (some ⟨m,q,b⟩)) := by
  refine p.unchanged ?_ rfl
  funext l
  by_cases eq : l = k <;> simp [backing,Lock.Heap.exchange,Shared.put,eq,has]

variable {id ptr : UInt64}
private theorem other (diff : k ≠ id) (no : Private h id ptr) (hit : backing h k = some b) : b.data ≠ ptr := by
  obtain ⟨c,eq,rfl⟩ := Option.map_eq_some'.mp hit
  exact no k c diff eq

private theorem kept (p : Packed h) (no : Private h id ptr) (diff : k ≠ id) (hit : backing h k = some b) :
    b = Lock.full b.data ∧ b.data ≠ 0 ∧ ∃ v, ((h.exchange id next).write ptr change_).cells b.data = some (some v) := by
  simpa [Lock.Heap.write,Ne.symm (other diff no hit)] using p.live k b hit

theorem Packed.created (p : Packed h) (no : Private h id ptr) (pos : ptr ≠ 0) (elem : α) :
    Packed ((h.exchange id (some ⟨count,owner,Lock.full ptr⟩)).write ptr (some (some elem))) := by
  constructor
  · intro k b hit
    by_cases diff : k = id
    · simp [backing,diff] at hit
      subst b
      exact ⟨rfl,pos,elem,Lock.Heap.written _⟩
    · apply kept p no diff
      simpa [backing,Lock.Heap.exchange,Shared.put,diff] using hit
  · intro k l b c ne first second
    by_cases a : k = id <;> by_cases d : l = id <;>
      simp only [backing,Lock.Heap.write,Lock.Heap.exchange,Shared.put,a,d,↓reduceIte,Option.map_some,Option.some.injEq] at first second
    · exact (ne (a.trans d.symm)).elim
    · change some (Lock.full ptr) = some b at first
      cases first; exact Ne.symm (other d no second)
    · change some (Lock.full ptr) = some c at second
      cases second; exact other a no first
    · exact p.unique k l _ _ ne first second

theorem Packed.removed (p : Packed h) (no : Private h id ptr) : Packed ((h.exchange id none).write ptr none) := by
  have remains {k b} (eq : backing ((h.exchange id none).write ptr none) k = some b) : k ≠ id ∧ backing h k = some b := by
    by_cases diff : k = id
    · simp [backing,diff] at eq
    · exact ⟨diff,by simpa [backing,Lock.Heap.exchange,Shared.put,diff] using eq⟩
  constructor
  · intro k b hit; exact kept p no (remains hit).1 (remains hit).2
  · intro k l b c diff x y; exact p.unique k l _ _ diff (remains x).2 (remains y).2

theorem Packed.preserved (p : Packed h) (ok : s.ready e x h old) (link : attached s x old) :
    Packed (s.final_ e x h old) := by
  have no := p.exclusive ok link
  have slot := ok.2.1
  cases s <;> first | exact p | try exact p.replace slot
  case created => exact p.created (no rfl) ok.2.2.2.1 x.item
  case unlocked => exact p.created (no rfl) ok.2.2.1 x.item
  case closed => exact p.removed (no rfl)

end Vive.C.Sync.Carried
