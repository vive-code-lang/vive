-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Json
import Vive.Identifier

/-! Restore the published fields of a saved declaration. Concrete program
    admission still checks the linked bodies and their permissions. -/
namespace Vive.Core.Declarations

open Lean (Json toJson)

/-- A projection can name a qualified or generated symbol. -/
def validName (name : String) : Bool :=
  !name.isEmpty && !name.toList.any (fun c => c.isWhitespace || c == Char.ofNat 0)

private def optionalField (j : Json) (k : String) := (JsonInput.member j k).map (·.val)
private def field [Lean.FromJson α] (j : Json) (k : String) : Except String α := j.getObjValAs? α k
private def opt [Lean.FromJson α] (j : Json) (k : String) : Except String (Option α) :=
  match optionalField j k with
  | none | some .null => pure none
  | some v => some <$> Lean.fromJson? v

private def readFormal (j : Json) : Except String Formal := do
  let raw ← j.getObjVal? "ty"
  let t ← typeOfJson raw
  let name : String ← field j "name"
  let exact := fun (r : Json) (xs : List String) => r.getObj?.toOption.any (fun obj =>
    Lean.RBNode.fold (fun n _ _ => n+1) 0 obj == xs.length && xs.all (fun k => (r.getObjVal? k).isOk))
  if (t == .span || t.isByteView || t == .word) && !exact raw ["kind"] then
    throw s!"{name}: malformed Core scalar/view type"
  if (t matches .host (.record _)) && !exact raw ["kind","name"] then
    throw s!"{name}: malformed Core host input type"
  return ⟨name, t, ← field j "entry", ← field j "ok", ← field j "err", ← opt j "loanFrom",
    ← opt j "loanFromAny", ← opt j "pairedFrom", ← opt j "valueInput"⟩

/-- Saved declarations use the existing Core requirement projection. Unknown
    fields cannot silently erase an authority restriction. -/
private def requirementFields (j : Json) (fields : List String) : Except String Unit := do
  let object <- j.getObj?
  let allowed := fields ++ ["operation","location"]
  unless Lean.RBNode.fold (fun ok key _ => ok && allowed.contains key) true object do
    throw "unsupported checked Core requirement field"

private def requirementType (j : Json) : Except String Ty := do
  let ty <- typeOfJson j
  unless j == toJson (typeJson ty) do throw "malformed checked Core requirement type"
  return ty

private def requirementApplication (j : Json) (key := "procedure") : Except String ProcInstance := do
  let name : String ← field j key
  unless validName name do throw s!"invalid checked Core requirement {key}"
  let types : List Json ← field j "types"
  return ⟨name, ← types.mapM requirementType⟩

private def readRequirement (j : Json) : Except String Requirements.Use := do
  let kind : String <- field j "kind"
  let location : String := (<- opt j "location").getD ""
  let description : String := (<- opt j "operation").getD "checked projection"
  let origin : Requirements.Origin <-
    if description.startsWith "call '" && description.endsWith "'" then do
      let name := description.drop 6 |>.dropRight 1
      unless validName name do throw "invalid checked Core requirement origin"
      pure (.call name)
    else pure (.direct description)
  if ["selectedCall","workerSafe","isolated","sharedBank","permitted","deadlockFree"].contains kind then
    let extra := if kind == "sharedBank" then ["position"] else if kind == "permitted" then ["permissions"] else []
    requirementFields j (["kind","procedure","types"] ++ extra)
    let application ← requirementApplication j
    if kind == "sharedBank" then return .mk (.sharedBank application (← field j "position")) location origin none
    if kind == "deadlockFree" then return .mk (.restricted application .deadlockFree) location origin none
    if kind == "permitted" then
      let permissions : List String ← field j "permissions"
      let limit ← permissions.mapM (Effects.parsePermit [])
      return .mk (.restricted application (.allows limit)) location origin none
    if kind == "isolated" then return .mk (.isolated application) location origin none
    if kind == "workerSafe" then return .mk (.workerSafe application) location origin none
    -- The wire intentionally hides this selected body's private goal. Keep
    -- its reported call opaque; it must never become a property discharge.
    return .mk (.binding application) location origin (some application)
  if kind == "binding" then
    requirementFields j ["kind","method","types"]
    return .mk (.binding (← requirementApplication j "method")) location origin none
  if kind == "bytePlain" then
    requirementFields j ["kind","type"]
    let ty ← requirementType (← j.getObjVal? "type")
    return .mk (.bytePlain ty) location origin none
  if ["integerWidth","integerBits","integerOperand","integerValue"].contains kind then
    requirementFields j (if kind == "integerWidth" || kind == "integerBits" then ["kind","type"] else ["kind","type","value"])
    let ty ← requirementType (← j.getObjVal? "type")
    let limit ← match kind with
      | "integerWidth" => pure Requirements.IntegerLimit.width
      | "integerBits" => pure .unrestricted
      | "integerOperand" => .operand <$> field j "value"
      | _ => .stored <$> field j "value"
    return .mk (.integerLimit ty limit) location origin none
  let some property := Requirements.Property.ofName? kind
    | throw s!"unsupported checked Core requirement kind '{kind}'"
  requirementFields j (if kind == "dispose" then ["kind","type","ifFault"] else ["kind","type"])
  let ty <- requirementType (<- j.getObjVal? "type")
  if let some condition := optionalField j "ifFault" then
    let object ← condition.getObj?
    unless Lean.RBNode.fold (fun ok key _ => ok && ["procedure","types"].contains key) true object do
      throw "unsupported checked Core requirement application field"
    let application ← requirementApplication condition
    return .mk (.disposeOnFault application ty) location origin none
  return .mk (.property property ty) location origin none

private def typeTuples (j : Json) (key : String) : Except String (Option (List (List Ty))) := do
  let rows : Option (List (List Json)) ← opt j key
  rows.mapM fun ts => ts.mapM (·.mapM typeOfJson)

private def readReceiver (j : Json) : Except String ReceiverBinding := do
  return ⟨← typeOfJson (← j.getObjVal? "receiver"), ← field j "keyParams", ← field j "orderParams"⟩

private def readMember (j : Json) : Except String IR.InterfaceMember := do
  -- The public projection omits the sibling names used by Core linkage.
  return ⟨← field j "name", ← field j "method", []⟩

/-- Restore a published frame and its method bindings and requirements. -/
def Procedure.ofJson (j : Json) : Except String Procedure := do
  let rows : List Json ← field j "formals"
  let formals ← rows.mapM readFormal
  unless allDistinct (formals.map (·.name)) do throw "duplicate Core formal name"
  let rawRequirements : List Json <- match optionalField j "requirements" with
    | none => pure []
    | some _ => field j "requirements"
  let requirements <- rawRequirements.mapM readRequirement
  let receivers : Option (List Json) ← opt j "methodReceiverBindings"
  let effects : List String := (← opt j "effects").getD []
  let family : Option String ← match optionalField j "finiteDomains" with
    | none => pure none
    | some v => do
      let o ← v.getObj?
      pure (Lean.RBNode.fold (fun (_ : Option String) k _ => some k) none o)
  return {
    name := ← field j "name"
    params := ← field j "params"
    keyParams := ← field j "keyParams"
    orderParams := ← field j "orderParams"
    formals
    requirements
    explainRequirements := !rawRequirements.isEmpty && rawRequirements.all fun r =>
      (optionalField r "operation").isSome && (optionalField r "location").isSome
    methodBindings? := ← typeTuples j "methodBindings"
    methodFamilies? := ← typeTuples j "methodFamilies"
    methodReceiverBindings? := ← receivers.mapM (·.mapM readReceiver)
    interfaceMember? := ← (← opt j "interface").mapM readMember
    defaultOverrides := (← typeTuples j "defaultOverrides").getD []
    deadlockFree := (← opt j "deadlockFree").getD false
    spawn := effects.contains "spawn"
    floatParam? := family }

private def readAllocator (j : Json) : Except String StorageAllocator := do
  return ⟨← field j "allocate", ← field j "release"⟩

/-- Restore the representation, loan origins and fields visible to this caller. -/
def Nominal.ofJson (j : Json) : Except String Nominal := do
  let hostView := (← opt j "hostView").getD false
  let fields : List Json ← if hostView then field j "fields" else pure ((← opt j "fields").getD [])
  let resource : Bool ← if hostView then field j "resource" else pure ((← opt j "resource").getD false)
  if hostView then discard <| j.getObjVal? "anchor"
  let alternatives : List Json ← match optionalField j "alternatives" with
    | none => pure []
    | some a => Lean.fromJson? a
  let readFields ← fields.mapM fun f => do
    let name : String ← field f "name"
    let ty ← typeOfJson (← f.getObjVal? "ty")
    if hostView && (!validName name || f != Json.mkObj [("name",toJson name),("ty",toJson (typeJson ty))]) then
      throw s!"malformed or unsupported host field metadata: {name}"
    pure ({name,ty} : ReadableField)
  if hostView && !allDistinct (readFields.map (·.name)) then throw "duplicate host field name"
  let arms ← alternatives.mapM fun a => do
    let ts : List Json ← field a "payload"
    pure (← field a "name", ← ts.mapM typeOfJson)
  let anchor ← (← opt (α := Json) j "anchor").mapM typeOfJson
  let anchorView ← (← opt (α := Json) j "anchorView").mapM typeOfJson
  let paired ← (← opt (α := Json × Json) j "pairedRoots").mapM fun p => do pure (← typeOfJson p.1,← typeOfJson p.2)
  return {
    name := ← field j "name"
    params := ← field j "params"
    resource
    hostOwned := ← field j "hostOwned"
    constructible := ← field j "constructible"
    fields := readFields
    alternatives := arms
    anchor
    anchorView? := anchorView
    pairedRoots? := paired
    anchorField? := ← opt j "anchorField"
    pairedFields? := ← opt j "pairedFields"
    uses := (← opt j "derives").getD []
    openMethods := (← opt j "openMethods").getD []
    reprC := (← opt j "repr") == some "C"
    alignment := ← opt j "alignment"
    allocator := ← (← opt j "allocator").mapM readAllocator
    disposer := ← opt j "disposer"
    hostView }

end Vive.Core.Declarations
