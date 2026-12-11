-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames
import Vive.Core.DeferredIndex

/-! A procedure's named lenders and projections are resolved in
    declaration order on transfers and returns. -/
namespace Vive.Core.Check

abbrev LoanReader := LoanOrigin String → Result (LoanOrigin Nat (Option Nat))

def declaredLoan (d : Proc) (origins : LoanOrigin String) : Result (LoanOrigin Nat (Option Nat)) :=
  origins.mapM (slotIndex d) (fun _ => none)

/-- Procedures with no named origins never build this table. -/
structure LoanNames (d : Proc) where
  table : Thunk (SlotNames d.slots.toArray) := deferredIndex fun _ => SlotNames.ofSlots d.slots.toArray

namespace LoanNames

abbrev resolve (_ : LoanNames d) : LoanReader := declaredLoan d

private def indexed (names : LoanNames d) (ns : LoanOrigin String) :
    Result (LoanOrigin Nat (Option Nat)) :=
  ns.mapM (fun name => requireSlot name names.table.get.val[name]?) (fun _ => none)

@[csimp] private theorem resolve_eq : @resolve = @indexed := by
  funext d names ns
  simp only [resolve,indexed,declaredLoan,names.table.get.property,SlotNames.index_eq]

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
