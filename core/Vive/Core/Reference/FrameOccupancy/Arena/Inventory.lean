-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.Ownership.Arena
open Destination

abbrev Cells := Array (Cell Value)

/-- Charge the allocation and every pending resident to memory once,
    regardless of the number of references held by concurrent workers. -/
noncomputable def contents (a : Asset) (xs : Cells) := a.quota xs.size + a.frame (finish xs)

def sum (m : Memory) (f : Nat → Cells → Nat) :=
  weight (fun id => m.arenas[id]?.elim 0 (f id)) (List.range m.nextArena)

noncomputable def pending (a : Asset) (m : Memory) := sum m (fun _ => contents a)

/-- Reference mints an internal opaque handle at prepare and revokes
    it at finish without issuing a host destructor receipt. -/
noncomputable def handles (a : Asset) (m : Memory) :=
  sum m (fun id _ => a.value (.opaque "destinations" id))

def Unchanged (before after : Memory) := after.arenas = before.arenas ∧ after.nextArena = before.nextArena

theorem Unchanged.sum (same : Unchanged m n) (f : Nat → Cells → Nat) : sum n f = sum m f := by
  simp only [Arena.sum,same.1,same.2]

theorem unchanged_request (allowed : Reference.request policy m amount = (ok,after)) : Unchanged m after := by
  unfold Reference.request at allowed
  split at allowed <;> cases allowed <;> exact ⟨rfl,rfl⟩

theorem unchanged_release (v : Value) (m : Memory) : Unchanged m (release v m) := by
  obtain ⟨_,cost⟩ := Destruction.inventory_exists v
  rw [Destruction.release_inventory cost]
  exact ⟨rfl,rfl⟩

private theorem tally {f g : Nat → Nat} (n : Nat) (same : ∀ i < n, f i = g i) :
    weight f (List.range n) = weight g (List.range n) := by
  unfold weight
  rw [List.map_congr_left (fun i h => same i (List.mem_range.mp h))]

private theorem one {f g : Nat → Nat} (same : ∀ j, i ≠ j → f j = g j) (inside : i < n) :
    weight f (List.range n) + g i = weight g (List.range n) + f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [List.range_succ,weight.append,weight.cons,weight.nil]
    by_cases last : i = n
    · subst n
      rw [tally i (fun j h => same j (by omega))]; omega
    · have earlier := ih (by omega)
      rw [same n last]
      omega

theorem allocate (m : Memory) (xs : Cells) (cost : Nat → Cells → Nat) :
    sum {m with arenas := m.arenas.insert m.nextArena xs, nextArena := m.nextArena + 1} cost =
      sum m cost + cost m.nextArena xs := by
  simp only [sum,List.range_succ,weight.append,weight.cons,weight.nil,Nat.add_zero,
    Std.HashMap.getElem?_insert_self,Option.elim_some]
  congr 1
  exact tally _ (by intro j h; simp [Std.HashMap.getElem?_insert,Nat.ne_of_gt h])

theorem update (m : Memory) {id : Nat} (inside : id < m.nextArena) (has : m.arenas[id]? = some xs)
    (ys : Cells) (cost : Nat → Cells → Nat) :
    sum {m with arenas := m.arenas.insert id ys} cost + cost id xs = sum m cost + cost id ys := by
  let old := fun j => m.arenas[j]?.elim 0 (cost j)
  let new := fun j => (m.arenas.insert id ys)[j]?.elim 0 (cost j)
  have eq := one (f := new) (g := old) (by intro j h; simp [old,new,Std.HashMap.getElem?_insert,h]) inside
  simpa [sum,new,old,has] using eq

theorem remove (m : Memory) {id : Nat} (inside : id < m.nextArena) (has : m.arenas[id]? = some xs)
    (cost : Nat → Cells → Nat) :
    sum {m with arenas := m.arenas.erase id} cost + cost id xs = sum m cost := by
  let old := fun j => m.arenas[j]?.elim 0 (cost j)
  let new := fun j => (m.arenas.erase id)[j]?.elim 0 (cost j)
  have eq := one (f := new) (g := old) (by intro j h; simp [old,new,Std.HashMap.getElem?_erase,h]) inside
  simpa [sum,new,old,has] using eq

/-- Balance over frames and all open arenas. Handles are credits only
    for the internal arena marker, never for payloads or heap capacity. -/
def Balance (before : Asset → Nat) (m : Memory) (after : Asset → Nat) (n : Memory) :=
  Ownership.Balance (fun a => before a + pending a m + handles a n) m
    (fun a => after a + pending a n + handles a m) n

def Step (s : Slots) (m : Memory) (out : Effect) :=
  Balance (fun a => a.frame s) m (fun a => a.frame out.slots) out.mem

theorem Balance.trans (x : Balance s m t n) (y : Balance t n u q) : Balance s m u q :=
  ⟨Nat.le_trans x.1 y.1,fun a => by have := x.2 a; have := y.2 a; dsimp only at *; omega⟩

theorem Balance.extend (h : Balance s m t n) (outside : Asset → Nat) :
    Balance (fun a => s a + outside a) m (fun a => t a + outside a) n :=
  ⟨h.1,fun a => by have := h.2 a; dsimp only at *; omega⟩

theorem Balance.lift (old : Ownership.Balance s m t n) (untouched : Unchanged m n) : Balance s m t n :=
  ⟨old.1,fun a => by have := old.2 a; simp only [pending,handles,untouched.sum]; omega⟩

@[simp] theorem no_capacity (m : Memory) : handles .capacity m = 0 := by
  unfold handles sum
  apply weight.zero
  intro i _
  cases slot : m.arenas[i]? <;> simp [Asset.amount,Asset.units,Destruction.children,Destruction.localInventory]

@[simp] theorem no_owner (m : Memory) (i : Nat) : handles (.owner i) m = 0 := by
  unfold handles sum
  apply weight.zero
  intro j _
  cases slot : m.arenas[j]? <;> simp [Asset.amount,Asset.units,Destruction.children,Destruction.localInventory]

theorem Balance.funded (h : Balance s m t n)
    (before : s .capacity + pending .capacity m ≤ m.held) :
    t .capacity + pending .capacity n ≤ n.held := by
  simpa using Ownership.Balance.funded h (by simpa using before)

theorem Balance.heap (h : Balance s m t n)
    (before : s .capacity + pending .capacity m = m.held) :
    t .capacity + pending .capacity n = n.held := by
  have eq := h.2 .capacity
  simp only [Asset.held,Asset.released,no_capacity,before] at eq
  omega

theorem Balance.owner_count (h : Balance s m t n) (i : Nat)
    (before : s (.owner i) + pending (.owner i) m + m.released.toList.count i = if i < m.owners then 1 else 0) :
    t (.owner i) + pending (.owner i) n + n.released.toList.count i = if i < n.owners then 1 else 0 := by
  have eq := h.2 (.owner i)
  simp only [Asset.held,Asset.released,no_owner,Nat.add_zero,before] at eq
  omega

end Vive.Core.Reference.Ownership.Arena
