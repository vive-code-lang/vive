import Vive.Core.Typing.Type
import Vive.Core.Check.CallAccess
import Vive.Core.Check.SlotNames
import Vive.Core.WordLiteral
import Vive.Core.Requirements.Predicate
import Vive.Core.ScopedRecords

/-! Resolve typed instruction operands and check the permission of a single call argument. -/
namespace Vive.Core

def Check.findProc (p : Program) (name : String) : Result Proc :=
  (findDecl? p.procs Proc.name name).elim (.error s!"unknown procedure '{name}'") .ok

def Check.findRecord (p : Program) (name : String) : Result Record :=
  (findDecl? p.records Record.name name).elim (.error s!"unknown record '{name}'") .ok

open Check

def Check.validTy (p : Program) := validType (findRecord p)

theorem Check.validTy_iff (p : Program) :
    validTy p params localOK ty = .ok () ↔ Typing.Formed (findDecl? p.records Record.name) params localOK ty := by
  rw [validTy, validType_iff]
  have found : (fun n => (findRecord p n).toOption) = findDecl? p.records Record.name := by
    funext n
    unfold findRecord
    cases findDecl? p.records Record.name n <;> rfl
  rw [found]

private partial def scopedTy : Ty → String
  | .var n => "parameter " ++ n
  | .named n [] => "record " ++ n
  | .named n args => n ++ "<" ++ String.intercalate "," (args.map scopedTy) ++ ">"
  | .cell t => "cell<" ++ scopedTy t ++ ">"
  | .buf t => "buffer<" ++ scopedTy t ++ ">"
  | .slots t => "slots<" ++ scopedTy t ++ ">"
  | .slice t => "slice<" ++ scopedTy t ++ ">"
  | .ref t => "ref<" ++ scopedTy t ++ ">"
  | t => t.spelling

private def typeMismatch (slot : Slot) (ty : Ty) : String :=
  let showTy := if slot.ty.spelling == ty.spelling then scopedTy else Ty.spelling
  s!"'{slot.name}': expected {showTy ty}, found {showTy slot.ty}"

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
  if i < scope.arguments && (scope.slot i).origins.isNone then throw "a borrowed parameter cannot be rebound"
  return i

def ref (scope : OperandScope) (name : String) (ty : Ty) := scope.loan name (.ref ty)

end Check.OperandScope

def Check.refElem (d : OperandScope) (i : Nat) : Result Ty := do
  let slot := d.slot i
  let .ref elem := slot.ty | throw s!"'{slot.name}' is not a reference"
  return elem

/-- Check a single slot against the permission of a call formal. -/
def Check.checkCallType (d : Proc) (i : Nat) (formal : Ty) (read : Ordinals d := .direct d) : Result Unit :=
  let slot := read.val i
  if formal.acceptsCallArg slot.ty then .ok () else .error (typeMismatch slot formal)

def checkCallArg (d : Proc) (indices : List Nat) (i : Nat) (formal : Ty) : Result Unit :=
  if formal.requiresUniqueActual && indices.count i > 1 then .error "duplicate slot in call"
  else checkCallType d i formal

/-- The concrete invocation checker grants only the formal's permission, and
    an owning or exclusive whole-view formal cannot share a repeated actual. -/
theorem checkCallArg_admitted {d : Proc} {indices : List Nat} {i : Nat} {formal : Ty}
    (ok : checkCallArg d indices i formal = .ok ()) :
    (formal.requiresUniqueActual && indices.count i > 1) = false ∧
    formal.acceptsCallArg d.slots[i]!.ty = true := by
  simp only [checkCallArg, checkCallType, Ordinals.direct, slotAt_eq] at ok
  split at ok
  · cases ok
  · split at ok
    · simp_all [slotAt_eq]
    · cases ok

end Vive.Core
