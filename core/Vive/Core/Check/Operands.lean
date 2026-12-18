import Vive.Core.Check.Lookup
import Vive.Core.Check.CallAccess
import Vive.Core.Check.SlotNames
import Vive.Core.WordLiteral
import Vive.Core.Requirements.Predicate
import Vive.Core.ScopedRecords
import Vive.SourceSlots.Names

/-! Resolve typed instruction operands and check the permission of a single call argument. -/
namespace Vive.Core

open Check

def Check.typeMismatch (slot : Slot) (ty : Ty) (name := slot.name) : String :=
  -- Entry declarations keep bare identities. Quote them so a cyclic
  -- import can display its local name without translating the prose.
  let quote := fun n : String => if n.startsWith "#" then n else "“" ++ n ++ "”"
  let same := slot.ty.spelling == ty.spelling
  let showTy := Ty.spell {
    integer := fun t => t.name?.elim t.spelling quote
    nominal := fun n => if same then "record " ++ quote n else quote n
    parameter := fun n => if same then "parameter " ++ n else n }
  let expected := showTy ty
  let found := showTy slot.ty
  if name == SourceSlots.anonymousResult then
    s!"The unnamed result has type {found}, but this operation requires {expected}."
  else if (ty matches .ref _) && (slot.ty matches .ref _) && ty.referent.isScalar && slot.ty.referent.isScalar then
    s!"A shared reference must keep its scalar type (expected {expected}, found {found}). To read a value, give the result a scalar type. To lend a copy, convert the value before borrowing it."
  else s!"'{name}': expected {expected}, found {found}"

def Check.expectTy (slot : Slot) (ty : Ty) : Result Unit := do
  unless slot.ty == ty do throw (typeMismatch slot ty)

def Check.malformedInstruction (words : List String) : Result Op :=
  throw s!"unknown or malformed instruction '{String.intercalate " " words}'"

/-- One slot namespace for all operands resolved in a procedure body. -/
structure Check.OperandScope where
  decl : Proc
  slots : Array Slot
  arguments : Nat
  private names : Std.HashMap String Nat

namespace Check.OperandScope

def ofProc (d : Proc) : OperandScope :=
  let slots := d.slots.toArray
  ⟨d,slots,d.args.length,SlotNames.build slots⟩

def fromNames (d : Proc) (slots : Array Slot) (names : SlotNames slots) : OperandScope :=
  ⟨d,slots,d.args.length,names.val⟩

theorem fromNames_eq {slots : Array Slot} {d : Proc} (names : SlotNames slots) (h : slots = d.slots.toArray) :
    fromNames d slots names = ofProc d := by
  simp only [ofProc,fromNames,names.property,h]

def index (scope : OperandScope) (name : String) : Result Nat :=
  requireSlot name scope.names[name]?

def contains (scope : OperandScope) (name : String) : Bool :=
  scope.names.contains name

theorem index_eq (d : Proc) (name : String) :
    (ofProc d).index name = slotIndex d name :=
  SlotNames.index_eq d name

theorem index_iff (d : Proc) (name : String) (i : Nat) :
    (ofProc d).index name = .ok i ↔ slotIndex d name = .ok i := by
  rw [index_eq]

theorem located (d : Proc) (found : (ofProc d).index name = .ok i) : ∃ slot, d.slots[i]? = some slot ∧ slot.name = name := by
  rw [index_eq,slotIndex_names,List.findIdx?_map] at found
  change requireSlot name (d.slots.findIdx? (fun s => s.name == name)) = .ok i at found
  cases hit : d.slots.findIdx? (fun s => s.name == name) <;> rw [hit] at found
  · contradiction
  cases Except.ok.inj found
  obtain ⟨bound,named,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
  exact ⟨_,getElem?_pos d.slots _ bound,eq_of_beq named⟩

def slot (scope : OperandScope) (i : Nat) := scope.slots[i]!

def find? (scope : OperandScope) (name : String) : Option Slot :=
  scope.names[name]?.map scope.slot

theorem find?_eq (d : Proc) (name : String) :
    (ofProc d).find? name = d.slots.find? (·.name == name) := by
  change ((SlotNames.ofSlots d.slots.toArray).val[name]?).map (d.slots.toArray[·]!) = _
  rw [SlotNames.found_eq,←Array.find?_toList,List.toList_toArray]

def typed (scope : OperandScope) (name : String) (ty : Ty) : Result Nat := do
  let i ← scope.index name
  expectTy (scope.slot i) ty
  return i

def word (scope : OperandScope) (text : String) : Result Arg := do
  if let some n ← wordLiteral? text then return .lit n
  return .reg (← scope.typed text .word)

def float (scope : OperandScope) (name : String) : Result (Nat × IEEE.Precision) := do
  let i ← scope.index name
  let .fp prec := (scope.slot i).ty | throw s!"'{name}' must have type f32 or f64"
  return (i,prec)

def loan (scope : OperandScope) (name : String) (ty : Ty) : Result Nat := do
  let i ← scope.typed name ty
  if i < scope.arguments && (scope.slot i).origins.isNone then
    throw s!"borrowed parameter '{name}' cannot be rebound. Return a new loan and name its possible lenders with @."
  return i

def ref (scope : OperandScope) (name : String) (ty : Ty) := scope.loan name (.ref ty)

end Check.OperandScope

def Check.refElem (d : OperandScope) (i : Nat) : Result Ty := do
  let slot := d.slot i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

def Check.Caller.label (d : Caller) (name : String) := (d.labels.lookup name).getD name

/-- Check a single slot against the permission of a call formal. -/
def Check.checkCallType (d : Caller) (i : Nat) (formal : Ty) : Result Unit :=
  let slot := d.slot i
  if formal.acceptsCallArg slot.ty then .ok ()
  else .error (typeMismatch slot formal (d.label slot.name))

end Vive.Core
