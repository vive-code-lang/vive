-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.Check.SlotNames

/-! Resolve the named lenders of a procedure to their original arguments
    or positions. Both readers preserve the first match in declaration order. -/
namespace Vive.Core.Proc

variable {α β : Type}

private abbrev Prepared (query : String → α) :=
  {get : String → α // get = query}

private abbrev withNames (_d : Proc) (_width : Nat) (query : String → α)
    (_build : Unit → Prepared query) (read : (String → α) → β) :=
  read query

/-- Keep the thunk outside the reader's loop when Lean specializes it. -/
@[noinline] private def delayIndex {query : String → α} (build : Unit → Prepared query) :
    Thunk (Prepared query) := Thunk.mk build

/-- A common lender is the first input or the origin of the first result.
    Resolve it once. Other names share an index built on demand. -/
@[inline] private def indexedNames (d : Proc) (width : Nat) (query : String → α)
    (build : Unit → Prepared query) (read : (String → α) → β) :=
  if width ≤ 32 then read query
  else match d.args with
    | [] => read query
    | head :: _ =>
      let first := (head.origins.map LoanOrigin.first).getD head.name
      let answer := query first
      let index := delayIndex build
      read fun name => if first == name then answer else index.get.val name

@[csimp] private theorem indexedNames_eq : @withNames = @indexedNames := by
  funext α β d width query build read
  unfold indexedNames
  split
  · rfl
  · cases d.args with
    | nil => rfl
    | cons head rest =>
      unfold withNames
      apply congrArg read
      funext name
      split
      · exact congrArg query (eq_of_beq (by assumption)).symm
      · exact congrFun (delayIndex build).get.property.symm name

/-- Look up the argument named as the lender of a result. -/
@[inline] def withLenders (d : Proc) (width : Nat) (read : (String → Option Slot) → α) : α :=
  withNames d width (fun name => d.args.find? (·.name == name))
    (fun _ => ⟨(Analysis.NameIndex.first (·.name) d.args).get,rfl⟩) read

private def firstPosition (args : List Slot) (name : String) := args.findIdx (·.name == name)

private def positions (args : List Slot) : Prepared (firstPosition args) :=
  let slots := args.toArray
  let table := Check.SlotNames.build slots
  ⟨fun name => table[name]?.getD slots.size, by
    funext name
    dsimp only [firstPosition,table,slots]
    rw [Check.SlotNames.position,List.toList_toArray,List.size_toArray]
    cases hit : args.findIdx? (·.name == name)
    · exact (List.findIdx?_eq_none_iff_findIdx_eq.mp hit).symm
    · exact (List.findIdx?_eq_some_iff_findIdx_eq.mp hit).2.symm⟩

/-- Compare lenders by argument position across methods with different names.
    An absent name has ordinal `d.args.length`. -/
@[inline] def withLenderPositions (d : Proc) (width : Nat) (read : (String → Nat) → α) : α :=
  withNames d width (firstPosition d.args) (fun _ => positions d.args) read

end Vive.Core.Proc
