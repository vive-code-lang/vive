-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.FrameBoundary
import Vive.Core.Check.SlotDeclarations
import Vive.Core.Reference.Operations

/-! Relate checked occupancy to physical slots at procedure entry
    and across a weakening of the incoming facts. -/
namespace Vive.Core.Reference.FrameOccupancy
open Check Reference

/-- Definite occupancy in a checker state agrees with the concrete frame. -/
structure Realizes (live : Check.Live) (slots : Slots) : Prop where
  size_eq : live.size = slots.size
  present : ∀ (i : Nat) (state : SlotState), live[i]? = some state → ∀ b : Bool, state.present = some b →
    slots[i]?.join.isSome = b

theorem Realizes.absent {i : Nat} (h : Realizes live slots) (vacant : live[i]! = .vacant) :
    slots[i]?.join = none := by
  by_cases inside : i < live.size
  · have state : live[i]? = some .vacant := by
      rw [getElem?_pos live i inside, ← getElem!_pos live i inside, vacant]
    have empty := h.present i .vacant state false rfl
    cases value : slots[i]?.join with
    | none => rfl
    | some x => rw [value] at empty; contradiction
  · have outside : ¬i < slots.size := h.size_eq ▸ inside
    simp [getElem?_neg slots i outside]

private theorem entry_present {slot : Slot} (ran : Check.entrySlot d slot = .ok state) :
    state.present = some slot.live := by
  cases source : slot.live <;> cases root : slot.origins <;>
    simp [Check.entrySlot, source, root, bind, Except.bind, pure, Except.pure] at ran
  all_goals try (subst state; rfl)
  rename_i named
  cases found : declaredLoan d named <;> simp [found,Except.mapError] at ran
  subst state
  rfl

private theorem entry_bits {xs : List Slot} (ran : xs.mapM (Check.entrySlot d) = .ok ys) :
    ys.map SlotState.present = xs.map (fun slot => some slot.live) := by
  induction xs generalizing ys with
  | nil => cases ran; rfl
  | cons slot rest ih =>
    rw [List.mapM_cons] at ran
    obtain ⟨state,head,remaining⟩ := Result.bind_ok ran
    obtain ⟨states,tail,done⟩ := Result.bind_ok remaining
    cases done
    simp only [List.map_cons, entry_present head, ih tail]

private theorem entry_map {d : Proc} {states : Check.Live}
    (typed : d.slots.toArray.mapM (Check.entrySlot d) = .ok states) :
    states.toList.map SlotState.present = d.slots.map (fun slot => some slot.live) := by
  rw [Array.mapM_eq_mapM_toList] at typed
  simp only [List.toList_toArray] at typed
  cases made : d.slots.mapM (Check.entrySlot d) with
  | error e => simp [made, Functor.map, Except.map] at typed
  | ok items =>
    simp [made, Functor.map, Except.map] at typed
    subst states
    simpa using entry_bits made

theorem declared_locals (ran : Check.checkSlotDeclarations p d = .ok ()) :
    ∀ slot ∈ d.locals, slot.live = slot.byteSource.isSome ∧ slot.byteSource.all (·.admitted d.args) = true := by
  intro slot member
  have valid := Check.initial_locals ran slot member
  exact ⟨valid.live,valid.admitted⟩

/-- Live read-only byte parameters hold concrete byte descriptors. -/
def ByteInputs (d : Proc) (args : Slots) : Prop :=
  ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.ty = .bytes → a.live = true →
    ∃ view : ByteView, args[i]? = some (some (Value.byteView view))

private theorem entry_slot {j : Nat} (p : CheckedProc) (args : Slots)
    (arity : args.size = p.decl.args.length)
    (inputs : ∀ (i : Nat) (slot : Slot), p.decl.args[i]? = some slot →
      args[i]?.join.isSome = slot.live)
    (byteInputs : ByteInputs p.decl args)
    (locals : ∀ slot ∈ p.decl.locals, slot.live = slot.byteSource.isSome ∧ slot.byteSource.all (·.admitted p.decl.args) = true)
    (found : p.decl.slots[j]? = some slot) :
    (entrySlots p args)[j]?.join.isSome = slot.live := by
  by_cases formal : j < p.decl.args.length
  · rw [Proc.slots, List.getElem?_append_left formal] at found
    rw [entrySlots, Array.getElem?_append_left (by omega)]
    exact inputs _ _ found
  · have past : p.decl.args.length ≤ j := by omega
    rw [Proc.slots, List.getElem?_append_right past] at found
    rw [entrySlots, Array.getElem?_append_right (by omega), Array.getElem?_map, arity]
    simp only [List.getElem?_toArray, found, Option.map_some]
    obtain ⟨live,accepted⟩ := locals slot (List.mem_of_getElem? found)
    rw [live]
    change ((slot.byteSource.bind (initialView args)).map Value.byteView).isSome = slot.byteSource.isSome
    cases b : slot.byteSource with
    | none => simp [b]
    | some init =>
      cases init with
      | literal val => simp [initialView]
      | input src =>
        cases param : p.decl.args[src]? with
        | none => simp [b,ByteSource.admitted,param] at accepted
        | some root =>
          have both : root.ty = .bytes ∧ root.live = true := by simpa [b,ByteSource.admitted,param] using accepted
          obtain ⟨view,present⟩ := byteInputs src root param both.1 both.2
          simp [initialView,present]

/-- The shape of incoming arguments is the host/caller precondition. Normal
    locals start empty, and immutable views start with their declared descriptor. -/
theorem entry (p : CheckedProc) (args : Slots)
    (typed : p.decl.slots.toArray.mapM (Check.entrySlot p.decl) = .ok states)
    (arity : args.size = p.decl.args.length)
    (inputs : ∀ (i : Nat) (slot : Slot), p.decl.args[i]? = some slot →
      args[i]?.join.isSome = slot.live)
    (byteInputs : ByteInputs p.decl args)
    (declarations : Check.checkSlotDeclarations source p.decl = .ok ()) :
    Realizes states (entrySlots p args) := by
  have locals := declared_locals declarations
  have bits := entry_map typed
  constructor
  · have len := congrArg List.length bits
    simpa [entrySlots, arity, Proc.slots] using len
  · intro i state atI b known
    have cell := congrArg (fun xs : List (Option Bool) => xs[i]?) bits
    simp only [List.getElem?_map, Array.getElem?_toList, atI, Option.map_some, known] at cell
    cases found : p.decl.slots[i]? with
    | none => simp [found] at cell
    | some slot =>
      simp [found] at cell
      exact (entry_slot p args arity inputs byteInputs locals found).trans (Option.some.inj (cell.symm.trans known))

/-- At a merge, a successor can forget a definite fact. Every fact it retains
    must already hold on the incoming edge. -/
def Refines (incoming successor : Check.Live) : Prop :=
  successor.size = incoming.size ∧ ∀ (i : Fin successor.size) (b : Bool),
    successor[i].present = some b → incoming[i.val]!.present = some b

instance (incoming successor : Check.Live) : Decidable (Refines incoming successor) := by
  unfold Refines
  infer_instance

theorem Realizes.weaken (h : Realizes incoming slots) (edge : Refines incoming successor) :
    Realizes successor slots := by
  refine ⟨edge.1.trans h.size_eq, ?_⟩
  intro i state found b known
  by_cases inside : i < successor.size
  · have old : i < incoming.size := edge.1 ▸ inside
    rw [getElem?_pos successor i inside] at found
    cases found
    have kept := edge.2 ⟨i,inside⟩ b known
    rw [getElem!_pos incoming i old] at kept
    exact h.present i incoming[i] (getElem?_pos incoming i old) b kept
  · simp [getElem?_neg successor i inside] at found

end Vive.Core.Reference.FrameOccupancy
