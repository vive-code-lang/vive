-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage

/-! The descending visits in a storage destructor. The result includes
the allocation's contents at the free hook, after any child drops
and before the descriptor's counters reset. -/
namespace Vive.C.Resources

def Storage.mask (s : Storage) : List Bool :=
  match s.phase with
  | .buffer => List.replicate s.len true
  | .compact read kept =>
    List.replicate kept true ++ List.replicate (read-kept) false ++ List.replicate (s.len-read) true
  | .slots _ flags => if s.len = 0 then [] else flags.take s.capacity

abbrev Visit α β := α → Option (α × List β)

/-- Iterate from the upper end. An unmarked element remains in its original position. -/
def walk (visit : Visit α β) : List Bool → List α → Option (List α × List β)
  | [],xs => some (xs,[])
  | _ :: _,[] => none
  | active :: bits,x :: xs => do
    let (rest,trail) ← walk visit bits xs
    if !active then return (x :: rest,trail)
    let (next,events) ← visit x
    return (next :: rest,trail ++ events)

structure Disposal (α β : Type) where
  cleared : Storage
  allocation : Allocation
  snapshot : List α
  events : List β

def Storage.dispose (free : Retire) (s : Storage) (cells : List α) (visit : Option (Visit α β)) :
    Option (Disposal α β) := do
  let (xs,log) ← match visit with
    | none => some (cells,[])
    | some go => walk go s.mask cells
  let (state,p) ← free (s.atFree visit.isSome)
  return ⟨state,p,xs,log⟩

theorem Storage.empty_buffer (ptr cap) (cells : List α) (visit : Option (Visit α β)) :
    Storage.dispose retire ⟨ptr,cap,0,.buffer⟩ cells visit = some ⟨⟨none,0,0,.buffer⟩,⟨ptr,cap⟩,cells,[]⟩ := by
  cases visit <;> rfl

def adjusted (f : α → α) : List Bool → List α → List α
  | b :: bs,x :: xs => (if b then f x else x) :: adjusted f bs xs
  | _,xs => xs

def trail (f : α → List β) (xs : List α) := xs.foldr (fun x rest => rest ++ f x) []

theorem walk_spec (visit : Visit α β) (f : α → α) (g : α → List β) (bits : List Bool) (xs : List α)
    (room : bits.length ≤ xs.length)
    (each : ∀ x ∈ marked bits xs, visit x = some (f x,g x)) :
    walk visit bits xs = some (adjusted f bits xs,trail g (marked bits xs)) := by
  induction bits generalizing xs with
  | nil => cases xs <;> rfl
  | cons b bits ih =>
    cases xs with
    | nil => simp at room
    | cons x xs =>
      have bound : bits.length ≤ xs.length := Nat.le_of_succ_le_succ room
      cases b with
      | false =>
        have rest := ih xs bound each
        simp [walk,rest,marked,adjusted]
      | true =>
        obtain ⟨first,tail⟩ := List.forall_mem_cons.mp each
        have rest := ih xs bound tail
        simp [walk,rest,first,marked,adjusted,trail]

theorem walk_identity (bits : List Bool) (xs : List α) (room : bits.length ≤ xs.length) :
    walk (fun x => some (x,([] : List β))) bits xs = some (xs,[]) := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih =>
    cases xs with
    | nil => simp at room
    | cons x xs =>
      have tail := ih xs (Nat.le_of_succ_le_succ room)
      cases b <;> simp [walk,tail]

end Vive.C.Resources
