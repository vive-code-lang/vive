-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception


/-!
# The addresses of a release journal

A link designates the static head or the next pointer within a
live heap node. The cursor names the null link at the end. Chain
records the node identities and payloads in traversal order.
-/
namespace Vive.C.Service.Runtime.Receipts

inductive Link where
  | head
  | next (address : Nat)
  deriving DecidableEq

structure Node (α : Type) where
  address : Nat
  payload : α

structure Pool (α : Type) where
  value : Nat → Option α := fun _ => none
  link : Link → Option Nat := fun _ => none

namespace Pool
variable (s : Pool α)

def fresh (i : Nat) := s.value i = none

def valid : Link → Prop
  | .head => True
  | .next i => (s.value i).isSome

def allocate (entry : Node α) (ptr : Option Nat) : Pool α :=
  ⟨fun i => if i = entry.address then some entry.payload else s.value i,
   fun link => if link = .next entry.address then ptr else s.link link⟩

def set (slot : Link) (ptr : Option Nat) : Pool α :=
  {s with link := fun x => if x = slot then ptr else s.link x}

def erase (id : Nat) : Pool α :=
  {s with value := fun i => if i = id then none else s.value i}

@[simp] theorem newValue : (s.allocate x tail).value x.address = some x.payload := by simp [allocate]
@[simp] theorem newLink : (s.allocate x tail).link (.next x.address) = tail := by simp [allocate]
@[simp] theorem readAt : (s.set target tail).link target = tail := by simp [set]
@[simp] theorem setVal : (s.set target tail).value i = s.value i := rfl
@[simp] theorem freshErase : (s.erase i).fresh i := by simp [erase,fresh]

theorem outside (ok : s.valid loc) (unissued : s.fresh i) : loc ≠ .next i := by
  rintro rfl
  simp [valid,show s.value i = none from unissued] at ok

theorem allocate_valid (ok : s.valid loc) : (s.allocate x ptr).valid loc := by
  cases loc
  · trivial
  · simp only [valid,allocate]
    split <;> first | rfl | exact ok

end Pool

inductive Chain (s : Pool α) : Link → List (Node α) → Link → Prop
  | nil (ok : s.valid slot) (last : s.link slot = none) : Chain s slot [] slot
  | cons (ok : s.valid slot) (head : s.link slot = some x.address) (value : s.value x.address = some x.payload)
      (tail : Chain s (.next x.address) xs last) : Chain s slot (x::xs) last

namespace Chain
variable {p : Pool α} (xs : Chain p slot items last)
include xs

theorem last_valid : p.valid last ∧ p.link last = none := by
  induction xs with
  | nil valid null => exact ⟨valid,null⟩
  | cons _ _ _ _ ih => exact ih

theorem addressed (seen : x ∈ items) : p.value x.address = some x.payload := by
  induction xs with
  | nil => contradiction
  | cons _ _ exists_ _ ih =>
    cases List.mem_cons.mp seen with
    | inl eq => exact eq.symm ▸ exists_
    | inr mem => exact ih mem

theorem fresh (clear : p.fresh i) : i ∉ items.map Node.address := by
  intro mem
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  exact (by cases (xs.addressed hit).symm.trans clear)

theorem allocate (unused : p.fresh x.address) (next : Option Nat) :
    Chain (p.allocate x next) slot items last := by
  induction xs with
  | nil ok last =>
    refine .nil (p.allocate_valid ok) ?_
    simpa [Pool.allocate,p.outside ok unused] using last
  | @cons slot rest tail old live ptr exists_ _ ih =>
    have notOld : old.address ≠ x.address := by
      intro eq
      rw [eq,unused] at exists_
      cases exists_
    exact .cons (p.allocate_valid live) (by simpa [Pool.allocate,p.outside live unused] using ptr)
      (by simpa [Pool.allocate,notOld] using exists_) ih

theorem link (value : p.value x.address = some x.payload) (null : p.link (.next x.address) = none)
    (distinct : Link.next x.address ≠ last) :
    Chain (p.set last (some x.address)) slot (items ++ [x]) (.next x.address) := by
  induction xs with
  | nil ok _ =>
    refine .cons ok (Pool.readAt _) value (.nil ?_ ?_)
    · simp [Pool.valid,value]
    · simpa [Pool.set,distinct] using null
  | @cons slot rest tail old live ptr exists_ chain ih =>
    have ne : slot ≠ tail := fun eq => by rw [eq,chain.last_valid.2] at ptr; cases ptr
    exact .cons live (by simpa [Pool.set,ne] using ptr) exists_ (ih distinct)

end Chain

end Vive.C.Service.Runtime.Receipts
