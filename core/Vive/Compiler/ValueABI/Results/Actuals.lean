-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Contracts
import Vive.Compiler.ValueABI.Results.Bindings
import Vive.Core.Reference.SlotTransfer

/-! Project current symbolic and physical slots in the order the
callee receives them. Only the result positions need distinct homes
for the callee's returned words to survive the positional restore. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference SlotTransfer
variable {entry : Plan} {s : Bindings entry} {args : List Nat}

def product (homes : Homes) (args : List Nat) : Homes := CallSlots.gather homes args

def Inside (args : List Nat) (size : Nat) := ∀ i ∈ args, i < size
instance : Decidable (Inside args n) := by unfold Inside; infer_instance

theorem projected (known : Knows w homes slots) (fits : Inside args homes.size) :
    Knows w (product homes args) (actuals slots args) := by
  refine ⟨by simp [product,← CallSlots.gather_eq],?_⟩
  intro j a h
  simp only [product,← CallSlots.gather_eq,List.getElem?_toArray,List.getElem?_map] at h
  cases pos : args[j]? with
  | none => simp [pos] at h
  | some i =>
    have room := fits i (List.mem_of_getElem? pos)
    rw [actuals_slot pos (known.size ▸ room)]
    apply known.cell
    simpa [pos,room,getElem!_pos homes i room] using h

structure Invocation (args : List Nat) (n k capacity : Nat) : Prop where
  size : args.length = n+k
  inside : Inside args capacity
  sole : ∀ i ∈ args.drop n, args.count i = 1
instance : Decidable (Invocation args n k capacity) :=
  decidable_of_iff (args.length = n+k ∧ Inside args capacity ∧ ∀ i ∈ args.drop n, args.count i = 1)
    ⟨fun ⟨size,bound,once⟩ => ⟨size,bound,once⟩,fun v => ⟨v.size,v.inside,v.sole⟩⟩

theorem item (call : Invocation args n k size) (within : j < k) :
    ∃ i, args[n+j]? = some i ∧ i < size ∧ args.count i = 1 := by
  have room : n+j < args.length := by rw [call.size]; omega
  have pos := getElem?_pos args (n+j) room
  have actual : (args.drop n)[j]? = some _ := List.getElem?_drop.trans pos
  exact ⟨_,pos,call.inside _ (List.mem_of_getElem? pos),call.sole _ (List.mem_of_getElem? actual)⟩

@[simp] theorem restored_size (slots : Slots) (args : List Nat) (out : Slots) :
    (restored slots args out).size = slots.size := by simp [restored,restoreArgs_size,moveArgs_size]

theorem returned (call : Invocation args n shape.width slots.size) (ok : Encoded shape out n) :
    Encoded shape (actuals (restored slots args out) args) n := by
  obtain ⟨value,xs,enc,cells⟩ := ok
  refine ⟨value,xs,enc,?_⟩
  intro j v hit
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  rw [enc.size] at bound
  obtain ⟨i,pos,inside,once⟩ := item call bound
  have raw := cells j v hit
  rw [actuals_slot pos (by simpa using inside),returns_to once pos inside (Array.getElem?_eq_some_iff.mp raw).1,raw]

def Filled (slots : Slots) (dest : List Nat) := ∀ i ∈ dest, ∃ v, slots[i]? = some (some (.word v))

theorem receivedWords (call : Invocation args n shape.width slots.size) (ok : Encoded shape out n) :
    Filled (restored slots args out) (args.drop n) := by
  intro i member
  obtain ⟨j,pos⟩ := List.mem_iff_getElem?.mp member
  rw [List.getElem?_drop] at pos
  have room := (List.getElem?_eq_some_iff.mp pos).1
  rw [call.size] at room
  have cell := ok.atWord (i := j) (by omega)
  rw [returns_to (call.sole i member) pos (call.inside _ (List.mem_of_getElem? pos)) (Array.getElem?_eq_some_iff.mp cell).1]
  exact ⟨_,cell⟩

private def mask (args : List Nat) (homes : Homes) :=
  homes.mapIdx (fun i a => if i ∈ args then none else a)

private theorem masked {i : Nat} (h : (mask args homes)[i]?.join = some a) :
    homes[i]?.join = some a ∧ i ∉ args := by
  rw [mask,Array.getElem?_mapIdx] at h
  by_cases clear : i ∈ args
  · cases pos : homes[i]? <;> simp [pos,clear] at h
  · exact ⟨by simpa [clear] using h,clear⟩

def Bindings.park (s : Bindings entry) (args : List Nat) : Bindings entry :=
  {s with homes := mask args s.homes, used := fun i a h => s.used i a (masked h).1}

theorem Known.park (h : Known s slots w) (args : List Nat) (out : Slots) :
    Known (s.park args) (restored slots args out) w := by
  refine ⟨⟨by simp [Bindings.park,mask,h.env.size],?_⟩,h.valid,h.path,h.extra⟩
  intro i a found
  obtain ⟨pos,other⟩ := masked found
  rw [outside other,h.env.cell i a pos]

end Vive.Compiler.ValueABI.Results
