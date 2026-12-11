-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Core.Reference.FrameOccupancy.Inventory
import ViveProofs.HostEntry.Typed

/-! The public calling convention uses one argument per live formal, in declaration order.
Initially vacant output slots consume no argument. Literal regions from the program
precede the regions introduced by host inputs. -/

namespace ViveProofs.HostEntry
open Vive.Core Reference FrameOccupancy.Composition

/-- The frame constructed from a procedure's headers and the host's argument list. -/
inductive Arguments (rs : List Record) : List Slot → List HostInput → Nat → List (Option Value) → Array ByteArray → Prop where
  | nil : Arguments rs [] [] start [] #[]
  | vacant (empty : s.live = false) (tail : Arguments rs ss inputs start args added) :
      Arguments rs (s :: ss) inputs start (none :: args) added
  | live (present : s.live = true) (head : Binding rs s.ty x start v first)
      (tail : Arguments rs ss inputs (start + first.size) args extra) :
      Arguments rs (s :: ss) (x :: inputs) start (some v :: args) (first ++ extra)

theorem Arguments.emitted (h : Arguments rs ss xs start args extra) : extra.toList = (HostEntry.emitted xs).map Region.data := by
  induction h with
  | nil => rfl
  | vacant _ _ ih => exact ih
  | live _ head _ ih => simp [HostEntry.emitted, head.emitted, ih]

theorem Arguments.arity (h : Arguments rs formals xs start slots added) :
    xs.length = (formals.filter Slot.live).length := by
  induction h <;> simp_all

/-- Initial ownership, allocation and release counters are zero. The only
preexisting memory is the literal pool and the host's supplied bytes. -/
def Initial (g : Checked) (d : Proc) (xs : List HostInput) (slots : Slots) (m : Memory) : Prop :=
  ∃ added, Arguments g.records d.args xs g.byteData.size slots.toList added ∧
    m = {regions := g.byteData.map ByteArray.mk ++ added}

theorem Binding.free (b : Binding rs ty x start v added) (a : Ownership.Asset) : a.value v = 0 := by
  cases b <;> try simp
  case integer => unfold integerValue; split <;> simp

private theorem Arguments.free (b : Arguments rs ss xs start slots added) (a : Ownership.Asset) :
    weight a.slot slots = 0 := by
  induction b with
  | nil => rfl
  | vacant _ _ ih => simpa
  | live _ head _ ih => simp [head.free, ih]

/-- The host transfers scalar values and borrowed descriptors. Any owned
resource in the call must therefore have been acquired inside it. -/
theorem Initial.free (b : Initial graph d inputs args m) (a : Ownership.Asset) : a.frame args = 0 := by
  obtain ⟨_, frame, _⟩ := b
  exact frame.free a

section
variable {resources : Resources}

private def Cell [Resources] (rs : List Record) (s : Slot) (cell : Option Value) : Prop :=
  cell.isSome = s.live ∧ ∀ v, cell = some v → Shaped rs (layout rs s.ty) v

private theorem Arguments.cells (h : Arguments rs ss xs start slots added) (forms : HostProducts rs)
    (fields : ∀ r ∈ rs, Typing.Nominal rs r) (tys : ∀ s ∈ ss, Typing.SlotType rs ps s.ty)
    (ready : Issued resources start (HostEntry.emitted xs)) :
    slots.length = ss.length ∧ ∀ (i : Nat) s, ss[i]? = some s → Cell rs s slots[i]?.join := by
  induction h with
  | nil => simp
  | vacant empty _ ih =>
    obtain ⟨count, check⟩ := ih (fun t hit => tys t (.tail _ hit)) ready
    refine ⟨by simp [count], ?_⟩
    intro i s found
    cases i with
    | zero => cases found; simp [Cell,empty]
    | succ i => exact check i s found
  | live occupied head _ ih =>
    rw [HostEntry.emitted, List.flatMap_cons] at ready
    have right := ready.right
    rw [← head.size] at right
    obtain ⟨count, check⟩ := ih (fun t hit => tys t (.tail _ hit)) right
    refine ⟨by simp [count], ?_⟩
    intro i s found
    cases i with
    | zero =>
      cases found
      refine ⟨occupied.symm, fun v eq => ?_⟩
      cases eq
      exact head.interpreted forms fields (tys _ (.head _)) ready.left
    | succ i => exact check i s found

private theorem asView (ty : Ty) (h : ty.isByteView) : layout rs ty = .bytes := by
  cases ty <;> first | rfl | contradiction

/-- Successful binding establishes the public entry precondition used by the
serial and scheduled execution proofs. -/
theorem Initial.interpreted (h : Initial graph proc.decl xs slots m) (forms : HostProducts graph.records)
    (typing : Typing.WellTyped graph name notes) (resolved : graph.findProc? name = some proc)
    (ready : Issued resources graph.byteData.size (emitted xs)) :
    Inputs graph.records proc.decl slots := by
  obtain ⟨_, args, _⟩ := h
  have member : proc ∈ graph.procs := List.mem_of_find?_eq_some (by simpa using resolved)
  have signature := (typing.atProc proc member).1.1
  obtain ⟨_, _, _, _, _, _, _, ty⟩ := signature
  have types : ∀ s ∈ proc.decl.args, Typing.SlotType graph.records proc.decl.params s.ty := by
    intro s hit
    have all : s ∈ proc.decl.slots := List.mem_append_left _ hit
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem all
    exact (ty (proc.decl.slots[i], i) (by
      simp [Typing.env, List.mk_mem_zipIdx_iff_getElem?, inside])).1
  obtain ⟨size, facts⟩ := args.cells forms typing.fields types ready
  have inSlot (i : Nat) s (hit : proc.decl.args[i]? = some s) : Cell graph.records s slots[i]?.join :=
    by simpa using facts i s hit
  have storage (i : Nat) s (hit : proc.decl.args[i]? = some s) (live : s.live = true) :
      ∃ v, slots[i]! = some v ∧ Shaped graph.records (layout graph.records s.ty) v := by
    obtain ⟨present, shape⟩ := inSlot i s hit
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (present.trans live)
    exact ⟨v, by simpa only [CallInventory.value_eq_join] using eq, shape v eq⟩
  refine ⟨by simpa using size, fun i s hit => (inSlot i s hit).1, ?_, storage⟩
  intro i s hit live view
  obtain ⟨v, eq, typed⟩ := storage i s hit live
  rw [asView s.ty view] at typed
  cases typed
  exact ⟨_, eq⟩

end

theorem Initial.typed (h : Initial graph proc.decl xs slots m) (forms : HostProducts graph.records)
    (typing : Typing.WellTyped graph name notes) (resolved : graph.findProc? name = some proc) :
    Inputs graph.records proc.decl slots :=
  h.interpreted forms typing resolved .any

namespace Arguments

abbrev State := MProd Slots (MProd (Array ByteArray) (List HostInput))

private theorem push_append (xs : Slots) (x : Option Value) (ys : List (Option Value)) :
    xs.push x ++ ys.toArray = xs ++ (x :: ys).toArray := by
  apply Array.toList_inj.mp
  simp

/-- A loop consuming exactly one input per live slot constructs the declared frame. -/
theorem loop_iff {rs : List Record} {slots : Slots} {before : Array ByteArray}
    {formals : List Slot} {xs : List HostInput} {step : Slot → State → Result (ForInStep State)}
    (count : xs.length = (formals.filter Slot.live).length) (result : State)
    (vacant : ∀ s args mem remaining, s.live = false →
      step s ⟨args, mem, remaining⟩ = .ok (.yield ⟨args.push none, mem, remaining⟩))
    (live : ∀ s args mem x remaining out, s.live = true →
      (step s ⟨args, mem, x :: remaining⟩ = .ok out ↔ ∃ v added, Binding rs s.ty x mem.size v added ∧
        out = .yield ⟨args.push (some v), mem ++ added, remaining⟩)) :
    forIn formals (⟨slots, before, xs⟩ : State) step = .ok result ↔
      ∃ args added, Arguments rs formals xs before.size args added ∧
        result = ⟨slots ++ args.toArray, before ++ added, []⟩ := by
  induction formals generalizing slots before xs with
  | nil =>
    have : xs = [] := by simpa using count
    subst xs
    constructor
    · intro eq; cases eq; exact ⟨[], #[], .nil, by simp⟩
    · rintro ⟨_, _, h, rfl⟩; cases h; simp [pure, Except.pure]
  | cons s ss ih =>
    rw [List.forIn_cons]
    cases yes : s.live
    · rw [vacant s _ _ _ yes]
      simp only [bind, Except.bind]
      have next := ih (slots := slots.push none) (before := before) (xs := xs) (by simpa [yes] using count)
      rw [next]
      constructor
      · rintro ⟨args, extra, more, rfl⟩
        exact ⟨_, _, .vacant yes more, by rw [push_append]⟩
      · rintro ⟨_, _, more, rfl⟩
        cases more with
        | vacant _ tail => exact ⟨_, _, tail, by rw [push_append]⟩
        | live h => simp [yes] at h
    · cases xs with
      | nil => simp [yes] at count
      | cons x xs =>
        have n : xs.length = (ss.filter Slot.live).length := by simpa [yes] using count
        constructor
        · intro done
          obtain ⟨out, got, rest⟩ := Result.bind_ok done
          obtain ⟨v, first, bound, rfl⟩ := (live _ _ _ _ _ out yes).mp got
          obtain ⟨args, added, tail, rfl⟩ := (ih n).mp rest
          exact ⟨_, _, .live yes bound (by simpa using tail), by rw [push_append, Array.append_assoc]⟩
        · rintro ⟨_, _, more, rfl⟩
          cases more with
          | vacant h => simp [yes] at h
          | live _ head tail =>
            have got := (live s slots before x xs _ yes).mpr ⟨_, _, head, rfl⟩
            rw [got]
            simp only [bind, Except.bind]
            apply (ih n).mpr
            rw [← Array.size_append] at tail
            exact ⟨_, _, tail, by rw [push_append, Array.append_assoc]⟩

end Arguments

end ViveProofs.HostEntry
