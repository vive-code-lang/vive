import Vive.Core.Check.CallAccess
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

partial def Check.validType (record : String → Result Record) (params : List String) (scopedSlot : Bool) : Ty → Result Unit
  | .word | .octet | .integer _ | .fp _ | .owner => pure ()
  | .boolean => pure ()
  | .host _ => throw "a borrowed host view cannot be stored or used as a type argument"
  | .span => throw "a borrowed span cannot be stored or used as a type argument"
  | .bytes | .mutbytes => throw "a borrowed byte view cannot be stored or used as a type argument"
  | .ref _ => throw "a borrowed reference cannot be stored or used as a type argument"
  | .view .. | .slice _ => throw "a borrowed slice cannot be stored or used as a type argument"
  | .var n => unless params.contains n do throw s!"unknown type parameter '{n}'"
  | .named n args => do
    let r ← record n
    if scopedSlot && !r.vtable.isEmpty then throw s!"'{n}' requires a borrowed interface receiver"
    if r.isHostView then throw "borrowed host records require a call-scoped slot"
    unless args.length == r.params.length do throw s!"'{n}' expects {r.params.length} type arguments"
    if r.isScoped && !scopedSlot then
      throw s!"scoped record '{n}' cannot be stored or used as a type argument"
    args.forM (validType record params false)
  | .array _ e | .cell e | .buf e | .slots e | .compact e => validType record params false e

def Check.validTy (p : Program) := validType (findRecord p)

private def withNamedSlot (d : Proc) (name : String) (found : Nat → Slot → Result α) : Result α :=
  search d.args 0 fun i => search d.locals i fun _ => throw s!"unknown slot '{name}'"
where
  search (slots : List Slot) (i : Nat) (missing : Nat → Result α) : Result α :=
    match slots with
    | [] => missing i
    | slot :: rest => if slot.name == name then found i slot else search rest (i + 1) missing

def Check.slotIndex (d : Proc) (name : String) : Result Nat :=
  withNamedSlot d name fun i _ => pure i

def Check.slotAt (d : Proc) (i : Nat) : Slot := search d.args i
where
  search : List Slot → Nat → Slot
    | [], i => d.locals[i]!
    | slot :: _, 0 => slot
    | _ :: rest, i + 1 => search rest i

private theorem slotAt_spec (d : Proc) (i : Nat) : Check.slotAt d i = d.slots[i]! := by
  have search_eq (xs : List Slot) (j : Nat) :
      Check.slotAt.search d xs j = (xs ++ d.locals)[j]! := by
    induction xs generalizing j with
    | nil => rfl
    | cons slot xs ih =>
      cases j with
      | zero => simp [Check.slotAt.search]
      | succ j => simpa [Check.slotAt.search] using ih j
  exact search_eq d.args i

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

def Check.typedSlot (d : Proc) (name : String) (ty : Ty) : Result Nat :=
  withNamedSlot d name fun i slot => do
    expectTy slot ty
    return i

def Check.wordArg (d : Proc) (s : String) : Result Arg := do
  if let some value ← wordLiteral? s then return .lit value
  return .reg (← typedSlot d s .word)

def Check.floatSlot (d : Proc) (name : String) : Result (Nat × IEEE.Precision) :=
  withNamedSlot d name fun i slot => do
    let .fp prec := slot.ty | throw s!"'{name}' must have type f32 or f64"
    return (i,prec)

def Check.loanTarget (d : Proc) (n : String) (ty : Ty) : Result Nat := do
  let dst ← typedSlot d n ty
  if dst < d.args.length && (slotAt d dst).origins.isNone then throw "a borrowed parameter cannot be rebound"
  return dst

def Check.localRef (d : Proc) (n : String) (elem : Ty) := loanTarget d n (.ref elem)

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
  ⟨d,slots,d.args.length,Std.HashMap.ofList ((slots.toList.map (·.name)).zipIdx.reverse)⟩

def index (scope : OperandScope) (name : String) : Result Nat :=
  scope.names[name]?.elim (.error s!"unknown slot '{name}'") pure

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

/-- Check a single slot against the permission of a call formal. -/
def Check.checkCallType (d : Proc) (i : Nat) (formal : Ty) : Result Unit :=
  let slot := slotAt d i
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
  simp only [checkCallArg, checkCallType, slotAt_spec] at ok
  split at ok
  · cases ok
  · split at ok
    · simp_all [slotAt_spec]
    · cases ok

end Vive.Core
