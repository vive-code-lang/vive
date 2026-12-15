-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Inventory
import Vive.Core.Destination.Reference

namespace Vive.Core.Reference.Ownership.Arena
open FrameOccupancy.Composition Destination

def Typed [Resources] (rs : List Record) (t : Ty) (xs : Cells) :=
  ∀ v, some v ∈ finish xs → Shaped rs (layout rs t) v

abbrev Tags := Nat → Ty

def Valid (rs : List Record) (types : Tags) (m : Memory) :=
  ∀ i : Nat, ∀ xs, m.arenas[i]? = some xs → i < m.nextArena ∧ Typed rs (types i) xs

theorem Valid.empty (rs : List Record) (types : Tags) : Valid rs types {} := by
  simp [Valid]

theorem Valid.keep (h : Valid rs tags m) (same : Unchanged m n) : Valid rs tags n := by
  simpa [Valid,same.1,same.2] using h

theorem Valid.replace {id : Nat} (h : Valid rs tags m) (bound : id < m.nextArena)
    (valid : Typed rs (tags id) cells) :
    Valid rs tags {m with arenas := m.arenas.insert id cells} := by
  intro i xs read
  by_cases same : id = i
  · subst i
    simp only [Std.HashMap.getElem?_insert_self,Option.some.injEq] at read
    exact ⟨bound,read ▸ valid⟩
  · exact h _ _ (by simpa [Std.HashMap.getElem?_insert,same] using read)

theorem Valid.erase {id : Nat} (h : Valid rs tags m) :
    Valid rs tags {m with arenas := m.arenas.erase id} := by
  intro i xs read
  by_cases same : id = i
  · subst i; simp at read
  · exact h _ _ (by simpa [Std.HashMap.getElem?_erase,same] using read)

theorem Valid.fresh (h : Valid rs tags m) (size : Nat) :
    Valid rs tags {m with nextArena := m.nextArena + 1, arenas := m.arenas.insert m.nextArena (Array.replicate size .vacant)} := by
  intro i xs read
  by_cases same : m.nextArena = i
  · subst i
    simp only [Std.HashMap.getElem?_insert_self,Option.some.injEq] at read
    subst xs
    exact ⟨Nat.lt_succ_self _,by simp [Typed,finish]⟩
  · obtain ⟨bound,items⟩ := h i xs (by simpa [Std.HashMap.getElem?_insert,same] using read)
    exact ⟨Nat.lt_succ_of_lt bound,items⟩

theorem contributes (a : Asset) (size : Nat) : contents a (Array.replicate size .vacant) = a.quota size := by
  unfold contents Asset.frame
  simp [finish,weight]

theorem claimVacant {cells : Cells} (free : cells[i]? = some .vacant) :
    claim? cells i = some (cells.setIfInBounds i .reserved) := by simp [claim?,free]

theorem reserved {cells held : Cells} (claimed : claim? cells i = some held) :
    finish held = finish cells := by
  unfold claim? at claimed
  split at claimed
  · rename_i free
    cases Option.some.inj claimed
    apply Array.ext (by simp [finish])
    intro j hj hj'
    by_cases eq : i = j
    · subst j
      obtain ⟨inside,hit⟩ := Array.getElem?_eq_some_iff.mp free
      simp [finish,hit]
    · apply Option.some.inj
      rw [←getElem?_pos (finish (cells.setIfInBounds i .reserved)) j hj,←getElem?_pos (finish cells) j hj']
      simp [finish,eq]
  · cases claimed

theorem settled (cells : Cells) (i : Nat) (value : Option Value) :
    finish (settle cells i value) = (finish cells).set! i value := by
  cases value <;> simp [finish,settle,Array.set!_eq_setIfInBounds,Array.map_setIfInBounds]

theorem Typed.settle [Resources] (items : Typed rs t cells) (value : Option Value)
    (good : ∀ v, value = some v → Shaped rs (layout rs t) v) :
    Typed rs t (Destination.settle cells i value) := by
  intro v hit
  rw [settled] at hit
  obtain ⟨j,at_⟩ := Array.mem_iff_getElem?.mp hit
  by_cases same : i = j
  · subst j
    have bound : i < (finish cells).size := by
      simpa using (Array.getElem?_eq_some_iff.mp at_).1
    exact good v (by simpa [Array.set!_eq_setIfInBounds,bound] using at_)
  · exact items _ (Array.mem_of_getElem? (by simpa [Array.set!_eq_setIfInBounds,same] using at_))

theorem charge (a : Asset) (held : cells[i]? = some .reserved) (value : Option Value) :
    contents a (settle cells i value) = contents a cells + a.slot value := by
  have empty : (finish cells)[i]? = some none := by simp [finish,held]
  have gain := weight.set a.slot empty value
  simp only [Asset.none,Nat.add_zero] at gain
  unfold contents
  rw [settled]
  unfold Asset.frame; rw [gain]; simp [settle,Nat.add_assoc]

theorem count (cells : Slots) :
    cells.foldl (fun n v => if v.isSome then n+1 else n) 0 = occupiedCells cells := by
  have all (xs : List (Option Value)) (n : Nat) :
      xs.foldl (fun n v => if v.isSome then n+1 else n) n = n + weight (fun v => if v.isSome then 1 else 0) xs := by
    induction xs generalizing n with
    | nil => simp
    | cons x rest ih => cases x <;> simp [ih,Nat.add_assoc]
  rw [←Array.foldl_toList,all,Nat.zero_add]; rfl

end Vive.Core.Reference.Ownership.Arena
