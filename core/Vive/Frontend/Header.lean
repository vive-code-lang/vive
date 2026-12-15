-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Signature.ResultTypes
import Vive.Frontend.Layouts.Groups
import Vive.Frontend.Capabilities
import Vive.Core.TypeSyntax
import Vive.Core.Check.LenderTypes
import Vive.Core.Foreign.Parameters

/-! Resolve the physical inputs and both exit contracts of a procedure. -/
namespace Vive.Frontend.Header
open Vive.Core
open Vive.Source (splitFields hasMarker)
open Vive.SourceSlots (identifier)

abbrev Resolve := List String → String → Result Ty

def groupPath (name : String) :=
  let parts := name.splitOn "."
  SourceSlots.operandRoot (parts.headD "") && parts.tail.all (Identifier.valid · true)

/-- Loan roots can use a protected operand, a marked slot or a group path. -/
def lender (name : String) : Result String :=
  if SourceSlots.operandRoot name || Identifier.privateName name || Layouts.hiddenOperand name ||
      (name.contains '.' && groupPath name)
  then .ok name else identifier name

def annotation (name spelling : String) : Result (String × Option (LoanOrigin String)) :=
  match Text.splitField? spelling '@' with
  | some (ty,none) => pure (ty, none)
  | some (ty,some roots) => match Text.splitField? roots '&' with
    | some (names,none) => do
      let first :: rest ← (splitFields names '|').mapM lender | throw "expected a borrow source"
      pure (ty, some (LoanOrigin.choices first rest ()))
    | some (a,some b) => do pure (ty, some (.product (← lender a) (← lender b)))
    | _ => throw "a paired position requires two view names"
  | _ => throw s!"expected one borrow-source annotation in '{name}:{spelling}'"

def slotType (resolve : Resolve) (params : List String) (location name spelling : String)
    (live : Bool) : Result Slot := do
  let (spelling, origins) ← annotation name spelling
  return { name, ty := ← resolve params spelling, live, origins, location := some location }

def slot (resolve : Resolve) (params : List String) (location token : String) : Result Slot := do
  let some (raw,some spelling) := Source.slotField? token | throw s!"expected name:type, got '{token}'"
  let (name, vacant) ← SourceSlots.storageSlotName raw
  slotType resolve params location name spelling (!vacant)

def editBinding (f : Source.Formal) : Result (Option FormalBinding) :=
  if f.mode != .edit then .ok none
  else if f.live then .ok (some (.edit f.name))
  else .error s!"edit input '{f.name}' must be live"

@[inline] def argument (resolve : Resolve) (params : List String) (loc : String)
    (typeOf : Source.Formal → Option String) (formal : Source.Formal) : Result Slot := do
  let spelling := (typeOf formal).getD "word"
  let binding ← editBinding formal
  return {(← slotType resolve params loc formal.name spelling formal.live) with brand := formal.brand, binding}

def arguments (resolve : Resolve) (params : List String) (loc : String)
    (signature : Source.Signature) : Result (List Slot) :=
  signature.withTypes fun typeOf => signature.formals.mapM (argument resolve params loc typeOf)

def exitSlot (token : String) : Result (String × Option String) :=
  match Source.slotField? token with
  | some slot => .ok slot
  | none => .error s!"invalid exit slot '{token}'"

def liveOnExit (resolve : Resolve) (params : List String) (kind : Option String) (arg : Slot) : Result Bool := do
  let some type := kind | return true
  if type == "vacant" then return false
  let (spelling, origins) ← annotation arg.name type
  let ty ← resolve params spelling
  if ty.isHostBorrow then throw "borrowed host values cannot escape as results"
  unless ty == arg.ty do throw s!"exit slot '{arg.name}' has the wrong type"
  if let some source := origins then
    unless arg.origins = some source do throw s!"exit slot '{arg.name}' has the wrong loan origin"
  return true

abbrev Lookup := String → Option Slot

/-- Both exits and the defaults use the same resolved argument types. -/
def byName (args : List Slot) : Result Lookup := do
  return (← Analysis.NameIndex.checked "argument name" (·.name) args).get

/-- Resolve only written result slots. The checked inputs themselves
    determine the inherited prefix and which names are already taken. -/
def exitNames (resolve : Resolve) (params : List String) (find : Lookup)
    (args : List Slot) (exit : Source.Exit) : Result (List String) := do
  let names ← collect exit.fields {} []
  return if exit.inheritEntry then args.foldr (fun s ns => if s.live then s.name :: ns else ns) names else names
where
  collect : List String → Std.HashSet String → List String → Result (List String)
    | [], _, names => pure names.reverse
    | token :: more, mentioned, names =>
      if hasMarker token '@' then collect more mentioned names else do
        let (name, kind) ← exitSlot token
        let some arg := find name | throw s!"unknown exit slot '{name}'"
        let (present, mentioned) := mentioned.containsThenInsert name
        -- Keep recursion in the success branch so Lean lowers it to a loop.
        if present || (exit.inheritEntry && arg.live) then
          throw s!"duplicate exit slot '{name}'"
        else
          let live ← liveOnExit resolve params kind arg
          collect more mentioned (if live then name :: names else names)

/-- Resolve declared input names before testing literal ranges. A lifted
    closure may append captures after the defaulted inputs. -/
def integerDefaultFits (ty : Option Ty) (n : Int) :=
  (ty.bind (·.intDomain?)).any (·.contains n)

def defaultFits (find : Lookup) (entry : String × Int) :=
  integerDefaultFits ((find entry.1).map (·.ty)) entry.2

def checkDefaults (signature : Source.Signature) (find : Lookup) : Result Unit := do
  let some values := signature.logical.bind (·.defaults?) | return ()
  if let some (name,n) := values.find? (!defaultFits find ·) then
    throw s!"default {n} for '{name}' requires an integer input in range"

/-- Open tables lend their shared results from the receiver. In an ordinary
    function a retained edit of a nominal product can also lend a window. -/
private def resultLender? (logical : Source.LogicalCall) (receiver? : Option String) (args : List Slot) :
    Option (Slot → Option String) := do
  if let some receiver := receiver? then
    return fun slot => (Foreign.receiverLoan? (slot.ty,slot.methodMode)).map fun _ => receiver
  let retained := args.filter (fun x => x.live && !logical.consumed.contains x.name)
  let owners := retained.any fun x => x.origins.isNone && (x.binding matches some (.edit _)) && (x.ty matches .named ..)
  let source ← loanSource? (retained.filterMap fun x => if x.ty.isLoanResult then some x.toField else none)
  return fun slot => if owners && slot.ty.isWindow then none else source slot.ty

/-- Resolve elided loans from the declared types before specialization. -/
def resultOrigins (sig : Source.Signature) (args : List Slot) : List Slot := Id.run do
  let some logical := sig.logical | return args
  let needs := fun (x : Slot) => !x.live && x.origins.isNone && x.ty.isLoanResult
  if (sig.member.isSome && sig.openReceiver?.isNone) || !args.any needs then return args
  let some source := resultLender? logical sig.openReceiver? args | return args
  let origin := fun f => if needs f then (source f).map (LoanOrigin.exact · ()) else f.origins
  return args.map fun f => {f with origins := origin f}

def read (resolve : Resolve) (imports : List Vive.Std.Library) (loc origin name : String)
    (isPrivate : Bool) (signature : Source.Signature) : Result Proc := do
  let declaration ← declaredProc name
  -- A standalone physical file can reach this reader without a Surface call index.
  checkProcedureName declaration.name
  let params := declaration.params
  let args ← arguments resolve params loc signature
  let find ← byName args
  checkDefaults signature find
  let yes ← exitNames resolve params find args signature.ok
  let refusal := if signature.err = signature.ok then Except.ok yes
    else exitNames resolve params find args signature.err
  let no ← refusal
  let valueInputs := (signature.formals.filter (·.byValue)).map (·.name)
  let capabilities ← Frontend.parseCapabilities imports signature
  return { imports, capabilities, name := declaration.name, params, args, locals := [], yes, no, labels := [], body := #[], location := loc,
           origin, isPrivate, bounds := declaration.bounds,
           valueInputs,
           takenInputs? := signature.logical.map (·.consumed.names),
           requiredReadOnly := signature.requiredReadOnly, spawn? := Source.spawnPermission isPrivate signature.spawn? }

end Vive.Frontend.Header
