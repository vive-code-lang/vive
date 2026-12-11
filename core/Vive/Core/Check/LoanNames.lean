-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames
import Vive.Core.DeferredIndex
import Vive.SourceSlots.Names

/-! A procedure's named lenders and projections are resolved in
    declaration order at entry, transfers and returns. -/
namespace Vive.Core.Check

abbrev LoanReader := LoanOrigin String → Result (LoanOrigin Nat (Option Nat))

def resultLabel (slot : Slot) : String :=
  if slot.name == SourceSlots.anonymousResult then s!"result of type {slot.ty.spelling}"
  else s!"result '{slot.name}'"

def wrongOrigin (slot : Slot) (origins : LoanOrigin String) : String :=
  s!"reference {resultLabel slot} must derive from '{String.intercalate "|" origins.roots}'"

def declaredLoan (d : Proc) (origins : LoanOrigin String) : Result (LoanOrigin Nat (Option Nat)) :=
  origins.mapM (slotIndex d) (fun _ => none)

/-- Procedures with no named origins never build this table. -/
structure LoanNames (d : Proc) where
  table : Thunk (Ordinals d × SlotNames d.slots.toArray) := deferredIndex fun _ =>
    let slots := d.slots.toArray
    (Ordinals.ofArray d slots rfl, SlotNames.ofSlots slots)

namespace LoanNames

abbrev slot (_ : LoanNames d) := slotAt d

private def byPosition (names : LoanNames d) := names.table.get.1.val

@[csimp] private theorem slot_eq : @slot = @byPosition := by
  funext d names
  exact names.table.get.1.property.symm

abbrev index (_ : LoanNames d) := slotIndex d

private def indexed (names : LoanNames d) (name : String) : Result Nat :=
  requireSlot name names.table.get.2.val[name]?

@[csimp] private theorem index_eq : @index = @indexed := by
  funext d names name
  simp only [index, indexed, names.table.get.2.property, SlotNames.index_eq]

abbrev resolve (names : LoanNames d) : LoanReader :=
  fun ns => ns.mapM names.index (fun _ => none)

end LoanNames

/-- Resolve a formal origin into the caller's argument slots. -/
def actualRoots (d : Proc) (args : List Nat) (ns : LoanOrigin String) :
    Result (LoanOrigin Nat (Option Nat)) :=
  ns.mapM (fun n => do return args[← slotIndex d n]!) (fun _ => none)

/-- A call shares the formal-name table and actual positions among
    its named results. Other calls need neither table. -/
structure CallRoots (d : Proc) (args : List Nat) where
  table : Thunk {binding : SlotNames.Table × Array Nat //
    binding = (SlotNames.build d.slots.toArray,args.toArray)} := deferredIndex fun _ => ⟨_,rfl⟩

namespace CallRoots

abbrev resolve (_ : CallRoots d args) : LoanReader := actualRoots d args

private def indexed (r : CallRoots d args) : LoanReader :=
  fun ns => ns.mapM (fun name => do
    let (formals,actuals) := r.table.get.val
    return actuals[← requireSlot name formals[name]?]!) (fun _ => none)

@[csimp] private theorem resolve_eq : @resolve = @indexed := by
  funext d args r ns
  simp only [resolve,actualRoots,indexed,r.table.get.property,SlotNames.index_eq]
  simp [getElem!_def]

end CallRoots
end Vive.Core.Check
