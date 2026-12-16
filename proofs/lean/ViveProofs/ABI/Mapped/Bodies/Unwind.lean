-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Sound
import Vive.Core.Reference.Typing.Ownership.Values
import Vive.Core.Native.MappedC.Bodies.Faults

namespace ViveProofs.ABI.Mapped.Bodies.Faults
open Vive.Core Reference Machine FrameOccupancy Composition
open Native.MappedC.Bodies.Faults (passive)

private theorem empty [BEq α] [LawfulBEq α] (xs : List α) (all : ∀ k, xs.count k = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a _ => have := all a; simp at this

private theorem inert (permission : ty.useParams rs .forget = some [])
    (seen : Shaped rs (layout rs ty) v) (m : Memory) : release v m = m := by
  obtain ⟨t,holds⟩ := Destruction.inventory_exists v
  have zero (a : Ownership.Asset) : a.units t = 0 :=
    (a.account holds).symm.trans ((Typed.inert_permission permission rfl).value a v seen)
  have owners := empty t.owners (fun i => zero (.owner i))
  have handles := empty t.handles (fun k => zero (.handle k))
  have size : t.capacity = 0 := zero .capacity
  simp [Destruction.release_inventory holds,Destruction.Inventory.apply,owners,handles,size]

private theorem drain (xs : List (Option Value)) (m : Memory)
    (quiet : ∀ v, some v ∈ xs → release v m = m) : xs.foldr releaseSlot m = m := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    rw [List.foldr_cons,ih (fun a h => quiet a (.tail _ h))]
    cases v with
    | none => rfl
    | some a => exact quiet a (.head _)

variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} (cert : Certificate source p name)
    (resolved : p.findProc? name = some q) (input_ : Inputs p.records q.decl args)
include cert resolved input_

theorem cleared (now : Provider.Current p policy (Supply p.records) q (entrySlots q args) f stack)
    (fits : f.slots.size = f.proc.decl.slots.length) (plain : passive p.records f.proc)
    (xs : List Nat) (m : Memory) (priority : List Nat := []) :
    releaseSlots (Cleanup.orderedSlots priority (moveArgs f.slots xs)) m = m := by
  rw [releaseSlots,←Array.foldr_toList]
  apply drain
  intro v moved
  have hv := (Cleanup.orderedSlots_perm priority (moveArgs f.slots xs)).mem_iff.mp moved
  obtain ⟨i,hi⟩ := Array.mem_iff_getElem?.mp (Array.mem_toList_iff.mp hv)
  have held : f.slots[i]?.join = some v := by
    have seen := congrArg Option.join hi
    rw [moveArgs_join] at seen
    split at seen <;> first | contradiction | exact seen
  have width : i < f.proc.decl.slots.length := by
    simpa [moveArgs_size,fits] using (Array.getElem?_eq_some_iff.mp hi).1
  have member : Check.slotAt f.proc.decl i ∈ f.proc.decl.slots := by
    rw [Check.slotAt_eq,getElem!_pos _ i width]
    exact List.getElem_mem _
  have ok := of_decide_eq_true (List.all_eq_true.mp plain _ member)
  apply inert ok
  exact cert.value resolved input_ now (by rw [liveAt,held])

theorem suspended (saved : Provider.SavedPath p policy (Supply p.records) q (entrySlots q args) child s stack)
    (plain : ∀ k ∈ stack, k.caller.slots.size = k.caller.proc.decl.slots.length ∧ passive p.records k.caller.proc)
    (m : Memory) : unwindStack stack m = m := by
  induction saved with
  | root => rfl
  | @push proc start tail pc slots name types xs ws y n values parents callee prev prior site prep found leaf ih =>
    obtain ⟨⟨width,quiet⟩,rest⟩ := List.forall_mem_cons.mp plain
    have fit : slots.size = proc.decl.slots.length := by simpa [Frame.save,moveArgs_size] using width
    have clean := cleared cert resolved input_ (f := ⟨proc,pc,slots⟩) ⟨_,prev,prior⟩ fit quiet xs m (proc.prioritiesAt pc)
    change unwindStack tail (releaseSlots (Cleanup.orderedSlots (proc.prioritiesAt pc) (moveArgs slots xs)) m) = m
    rw [clean]
    exact ih rest

end ViveProofs.ABI.Mapped.Bodies.Faults
