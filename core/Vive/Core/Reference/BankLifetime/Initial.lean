-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Evolution

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation World)
open System (Row)

def nonOwner (item : Option Value) := !(item matches some (.owner ..))

/-- The host has supplied no top-level word-array owner with unstamped metadata. -/
def Ready (args : Slots) := args.toList.all nonOwner = true
instance (args) : Decidable (Ready args) := by unfold Ready; infer_instance

theorem Ready.vacant {ss : Slots} {i : Nat} (h : Ready ss) (owned : ss[i]! = some (.owner token xs)) : False := by
  have inside := Ownership.inFrame owned
  rw [getElem!_pos ss i inside] at owned
  have absent := List.all_eq_true.mp h _ (List.mem_of_getElem? (l := ss.toList) (i := i) (by simpa [inside] using owned))
  contradiction

theorem Ready.enter (h : Ready ss) : Ready (entrySlots q ss) := by
  unfold Ready entrySlots
  rw [Array.toList_append,List.all_append,h]
  simp only [Bool.true_and,List.all_eq_true,Array.toList_map,List.mem_map]
  rintro _ ⟨slot,_,rfl⟩
  cases hit : initialLocal ss slot with
  | none => rfl
  | some v =>
    have view := initial_view hit
    cases v <;> first | rfl | contradiction

abbrev start (base : World) (q : CheckedProc) (args : Slots) (grants : Standard.Local) : Activation :=
  { frame := Machine.frame q args, held := grants
    banks := (Scheduler.privateBanks base (Scheduler.inputBanks args.size) q.decl.locals.length).1 }

theorem width : (start base q args grants).banks.size = args.size + q.decl.locals.length := by
  simp [start]

def initialName (cut privateBase i : Nat) := if i < cut then i else privateBase + (i-cut)

theorem initial_name {i : Nat} (at_ : (start base q args grants).banks[i]? = some r) :
    r = Row.empty (initialName args.size base.nextBank i) := by
  change (Scheduler.privateBanks base (Scheduler.inputBanks args.size) q.decl.locals.length).1[i]? = some r at at_
  by_cases live : i < args.size
  · rw [Scheduler.privateBanks_left (by simpa using live)] at at_
    simpa [initialName,live] using (Scheduler.inputBank at_).2
  · have outside : (Scheduler.inputBanks args.size).size ≤ i := by simpa using Nat.le_of_not_gt live
    simpa [initialName,live] using (Scheduler.privateBank outside at_).2

theorem initial_named (size : args.size ≤ base.nextBank) : Named (start base q args grants).banks := by
  intro i j r t left right same
  simp only [initial_name left,initial_name right,Row.empty] at same
  unfold initialName at same
  split at same <;> split at same <;> omega

theorem initial_valid (size : args.size ≤ base.nextBank) (ready : Ready args) : Valid (start base q args grants) :=
  ⟨initial_named size,fun _ _ _ _ _ held => (ready.enter.vacant held).elim⟩

end Vive.Core.Reference.BankLifetime
