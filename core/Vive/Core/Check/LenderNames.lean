-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.NameIndex
import Vive.Core.Check.SlotNames
import Vive.Core.DeferredIndex

/-! Resolve named lenders to their arguments, call bindings or frame positions.
    All readers preserve the first match in declaration order. -/
namespace Vive.Core

variable {α β : Type}

private abbrev Prepared (query : String → α) :=
  {get : String → α // get = query}

private abbrev withNames (_slots : List Slot) (_width : Nat) (query : String → α)
    (_build : Unit → Prepared query) (read : (String → α) → β) :=
  read query

/-- Resolve the first named lender on demand. Other lenders share an index.
    A frame without loans forces neither lookup. -/
@[inline] private def indexedNames (slots : List Slot) (width : Nat) (query : String → α)
    (build : Unit → Prepared query) (read : (String → α) → β) :=
  if width ≤ 32 then read query
  else match slots with
    | [] => read query
    | head :: _ =>
      let common := deferredIndex fun _ =>
        let first := ((slots.findSome? (·.origins)).map LoanOrigin.first).getD head.name
        (first,query first)
      let index := deferredIndex build
      read fun name =>
        let cached := common.get
        if cached.1 == name then cached.2 else index.get.val name

@[csimp] private theorem indexedNames_eq : @withNames = @indexedNames := by
  funext α β slots width query build read
  unfold indexedNames
  split
  · rfl
  · cases slots with
    | nil => rfl
    | cons head rest =>
      unfold withNames
      apply congrArg read
      funext name
      dsimp only
      split
      · exact congrArg query (eq_of_beq (by assumption)).symm
      · exact congrFun (deferredIndex build).get.property.symm name

/-- Look up the argument named as the lender of a result. -/
@[inline] def Proc.withLenders (d : Proc) (width : Nat) (read : (String → Option Slot) → α) : α :=
  withNames d.args width (fun name => d.args.find? (·.name == name))
    (fun _ => ⟨(Analysis.NameIndex.first (·.name) d.args).get,rfl⟩) read

/-- Resolve a formal lender to the actual slot passed at a call. -/
def Proc.boundLenders (d : Proc) (width : Nat) (bindings : List (Slot × Nat)) :
    Analysis.NameIndex (Option Nat) :=
  let name := fun x : Slot × Nat => x.1.name
  withNames d.args width (fun n => (bindings.find? (fun x => name x == n)).map Prod.snd)
    (fun _ =>
      let actuals := Analysis.Associations.indexBy name Prod.snd bindings
      ⟨fun n => actuals[n]?,funext (Analysis.Associations.lookup_indexBy name Prod.snd bindings)⟩)
    Analysis.NameIndex.mk

theorem Proc.boundLenders_get (d : Proc) (width : Nat) (bindings : List (Slot × Nat)) (n : String) :
    (d.boundLenders width bindings).get n = (bindings.find? (·.1.name == n)).map Prod.snd := rfl

private def firstPosition (frame : List Slot) (name : String) := frame.findIdx (·.name == name)

private def positions (frame : List Slot) : Prepared (firstPosition frame) :=
  let slots := frame.toArray
  let table := Check.SlotNames.build slots
  ⟨fun name => table[name]?.getD slots.size, by
    funext name
    dsimp only [firstPosition,table,slots]
    rw [Check.SlotNames.position,List.toList_toArray,List.size_toArray]
    cases hit : frame.findIdx? (·.name == name)
    · exact (List.findIdx?_eq_none_iff_findIdx_eq.mp hit).symm
    · exact (List.findIdx?_eq_some_iff_findIdx_eq.mp hit).2.symm⟩

/-- A method compares its formals. A linked frame compares formals and locals.
    In either list an absent name has ordinal `slots.length`. -/
@[inline] def Check.withSlotPositions (slots : List Slot) (width : Nat)
    (read : (String → Nat) → α) : α :=
  withNames slots width (firstPosition slots) (fun _ => positions slots) read

end Vive.Core
