-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Lifetime
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

namespace Vive.Core.Reference.BankLifetime
open Table (Flow)
open Scheduler (boot epoch)
open FrameOccupancy.Composition (Inputs layout Shaped Layout)

def ClosedInputs (rs : List Record) (d : Proc) := ∀ a ∈ d.args, a.live → layout rs a.ty ≠ .owner ∧ layout rs a.ty ≠ .value
instance (rs d) : Decidable (ClosedInputs rs d) := by unfold ClosedInputs; infer_instance

private theorem no_owner {l : Layout} (ok : l ≠ .owner ∧ l ≠ .value) (shape : Shaped rs l (.owner token cells)) : False := by
  cases shape <;> simp at ok

theorem ClosedInputs.ready (closed : ClosedInputs rs d) (argsOK : Inputs rs d args) : Ready args := by
  apply List.all_eq_true.mpr
  intro item at_
  cases item with
  | none => rfl
  | some v =>
    cases v <;> try rfl
    rename_i token xs
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp at_
    simp only [Array.getElem?_toList] at found
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have idx := getElem?_pos d.args i (argsOK.arity ▸ inside)
    have live := argsOK.present _ _ idx
    simp only [found,Option.join,Option.isSome_some] at live
    obtain ⟨value,slot,ok⟩ := argsOK.stored _ _ idx live.symm
    simp [CallInventory.value_eq_join,found] at slot
    subst value
    exact (no_owner (closed _ (List.mem_of_getElem? idx) live.symm) ok).elim

def suppliedBanks (args : Slots) := Table.frame args (System.initial args.size).toArray

private theorem supplied_row {args : Slots} {i : Nat} (got : (suppliedBanks args).get i = some x) :
    i < args.size ∧ x.row = System.Row.empty i ∧ args[i]! = x.value := by
  obtain ⟨_,row,val⟩ := Table.frame_get.mp got
  have bound : i < args.size := by simpa [System.initial] using (Array.getElem?_eq_some_iff.mp row).1
  exact ⟨bound,by simpa [System.initial,bound] using row.symm,val⟩

theorem supplied_names (bound : args.size ≤ hi) : (suppliedBanks args).NamedBelow hi := by
  constructor
  · intro i j x y left right eq
    have name := (supplied_row left).2.1
    have name' := (supplied_row right).2.1
    change Nat at i j
    simpa only [Resident.name,name,name',System.Row.empty] using eq
  · rintro x ⟨i,found⟩
    obtain ⟨index,name,_⟩ := supplied_row found
    simpa only [Resident.name,name,System.Row.empty] using Nat.lt_of_lt_of_le index bound

theorem supplied_start :
    let begin_ := boot q args grants mem 17
    Flow (suppliedBanks args) (2^63) (positions begin_.1) begin_.2.nextBank := by
  let base : Scheduler.World := {protocols := grants.shared,memory := mem}
  let banks := (System.initial args.size).toArray
  exact (enter q (w := base) (rs := banks) (args := args) (by simp [banks,System.initial])).trans Flow.pad

/-- A live generation at or beyond the cursor can only come from a
    directly supplied initial owner. It retains epoch zero and its token. -/
theorem imported (path : Flow (suppliedBanks args) initial table next)
    (saw : table.Holds key realm token xs) (raw : ¬table.Stamped key) :
    key.epoch = 0 ∧ ∃ original, args[key.bank]! = some (.owner token original) ∧ original.size ≤ xs.size := by
  obtain ⟨_,_,r,found,bank,age⟩ := saw
  have unissued (issued : epoch r < r.next) := raw ⟨_,found,bank.symm,age ▸ issued⟩
  rcases path.follows _ found with ⟨x,⟨i,supplied⟩,since⟩|fresh
  · obtain ⟨_,row,slot⟩ := supplied_row supplied
    have label : key.bank = i := bank.trans (since.name.symm.trans (congrArg System.Row.bank row))
    rcases since.payload _ _ rfl with ⟨orig,held,stamp,extent⟩|new
    · have zero : epoch x.row = 0 := by rw [row]; rfl
      exact ⟨age.trans (stamp.symm.trans zero),orig,label ▸ slot.trans held,extent⟩
    · exact (unissued new.2).elim
  · exact (unissued (fresh.minted _ _ rfl)).elim

end Vive.Core.Reference.BankLifetime
