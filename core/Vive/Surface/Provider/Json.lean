-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Provider.Model

/-! Read the caller-visible portion of a saved checked declaration projection.
    The file loader uses the checked Lean interface directly. -/
namespace Vive.Surface.Provider

open Lean (Json toJson)

/-- The command-line file loader uses the normal Source profile. Explicit saved
    projections can request the historical scalar control and opt into individual bindings. -/
def Access.ofJson (opts : Json) : Access := Id.run do
  if opts == .null then return {}
  let on := fun key => (opts.getObjValAs? Bool key).toOption.getD false
  return {outcomes := on "experimentalWordOutcomes", bytes := on "sourceByteBindings" || on "experimentalByteViews",
          mutableBytes := on "sourceByteBindings", spans := on "sourceSpanBindings", hosts := on "sourceHostBindings"}

partial def typeJson (t : Core.Ty) : Json := Id.run do
  let unary := fun (k : String) (t : Core.Ty) => Json.mkObj [("kind",toJson k),("element",typeJson t)]
  match t with
  | .var n => return Json.mkObj [("kind","parameter"),("name",toJson n)]
  | .named "mutslice" [a] => return unary "mutslice" a
  | .named n as => return Json.mkObj [("kind","nominal"),("name",toJson n),("arguments",toJson (as.map typeJson))]
  | .view w a => return unary (if w then "mutview" else "view") a
  | .array n a => return Json.mkObj [("kind","array"),("count",toJson n),("element",typeJson a)]
  | .buf a => return unary "buffer" a
  | .slots a => return unary "slots" a
  | .destinations a => return unary "destinations" a
  | .destination a => return unary "destination" a
  | .cell a => return unary "cell" a
  | .compact a => return unary "compact" a
  | .ref a => return unary "ref" a
  | .slice a => return unary "slice" a
  | .host (.record n) => return Json.mkObj [("kind","host-record"),("name",toJson n)]
  | .host (.slice e) => return unary "host-slice" (.host e.type)
  | _ => return Json.mkObj [("kind",toJson t.spelling)]

private def validName (name : String) :=
  !name.isEmpty && !name.toList.any (fun c => c.isWhitespace || c == Char.ofNat 0)

private def optionalField (j : Json) (k : String) := (j.getObjVal? k).toOption
private def field [Lean.FromJson α] (j : Json) (k : String) : Except String α := j.getObjValAs? α k
private def opt [Lean.FromJson α] (j : Json) (k : String) : Except String (Option α) :=
  match optionalField j k with
  | none | some .null => pure none
  | some v => some <$> Lean.fromJson? v

partial def typeOfJson (j : Json) : Except String Core.Ty := do
  let k : String ← field j "kind"
  let child := fun _ : Unit => do typeOfJson (← j.getObjVal? "element")
  match k with
  | "word" => return .word
  | "bool" => return .boolean
  | "u8" => return .octet
  | "f32" => return .fp .binary32
  | "f64" => return .fp .binary64
  | "owner" => return .owner
  | "span" => return .span
  | "bytes" => return .bytes
  | "mutbytes" => return .mutbytes
  | "str" => return .host .text
  | "host-record" => return .host (.record (← field j "name"))
  | "host-slice" =>
    match ← child () with
    | .host .text => return .host (.slice .text)
    | .host (.record n) => return .host (.slice (.record n))
    | _ => throw "invalid checked host slice element"
  | "parameter" => return .var (← field j "name")
  | "nominal" =>
    let args : List Json ← field j "arguments"
    return .named (← field j "name") (← args.mapM typeOfJson)
  | "view" | "mutview" => return .view (k == "mutview") (← child ())
  | "array" => return .array (← field j "count") (← child ())
  | "buffer" => return .buf (← child ())
  | "ref" => return .ref (← child ())
  | "slots" => return .slots (← child ())
  | "destinations" => return .destinations (← child ())
  | "destination" => return .destination (← child ())
  | "cell" => return .cell (← child ())
  | "compact" => return .compact (← child ())
  | "slice" => return .slice (← child ())
  | "mutslice" => return .named "mutslice" [← child ()]
  | _ =>
    if k.startsWith "range<" then return .ofIntDomain (← Core.IntDomain.parseRange (((k.drop 6).dropRight 1).splitOn ","))
    if let some r := Core.IntRep.ofName? k then return .ofIntDomain (.full r)
    throw s!"unknown checked Core kind '{k}'"

private def formal (j : Json) : Except String Formal := do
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

private def requirementType (j : Json) : Except String Core.Ty := do
  let ty <- typeOfJson j
  unless j == typeJson ty do throw "malformed checked Core requirement type"
  return ty

private def requirementTypes (j : Json) : Except String (List Core.Ty) := do
  let types : List Json <- field j "types"
  types.mapM requirementType

private def requirementApplication (j : Json) : Except String Core.Requirements.Application := do
  let object <- j.getObj?
  unless Lean.RBNode.fold (fun ok key _ => ok && ["procedure","types"].contains key) true object do
    throw "unsupported checked Core requirement application field"
  let name : String <- field j "procedure"
  unless validName name do throw "invalid checked Core requirement procedure"
  let types <- requirementTypes j
  return .mk name types

private def requirementProperty : String -> Option Core.Requirements.Property
  | "dispose" => some .dispose | "mobile" => some .mobile
  | "cObject" => some .cObject
  | "sharedElement" => some .sharedElement | "key" => some .key
  | "ord" => some .order | "copy" => some .duplicate | "forget" => some .forget
  | _ => none

private def requirement (j : Json) : Except String Core.Requirements.Use := do
  let kind : String <- field j "kind"
  let location : String := (<- opt j "location").getD ""
  let description : String := (<- opt j "operation").getD "checked projection"
  let origin : Core.Requirements.Origin <-
    if description.startsWith "call '" && description.endsWith "'" then do
      let name := description.drop 6 |>.dropRight 1
      unless validName name do throw "invalid checked Core requirement origin"
      pure (.call name)
    else pure (.direct description)
  if ["selectedCall","workerSafe","isolated","sharedBank","permitted","deadlockFree"].contains kind then
    let extra := if kind == "sharedBank" then ["position"] else if kind == "permitted" then ["permissions"] else []
    requirementFields j (["kind","procedure","types"] ++ extra)
    let name : String <- field j "procedure"
    unless validName name do throw "invalid checked Core requirement procedure"
    let types <- requirementTypes j
    let application : Core.Requirements.Application := .mk name types
    if kind == "sharedBank" then return .mk (.sharedBank application (← field j "position")) location origin none
    if kind == "deadlockFree" then return .mk (.restricted application .deadlockFree) location origin none
    if kind == "permitted" then
      let permissions : List String ← field j "permissions"
      let limit ← permissions.mapM (Core.Effects.parsePermit [])
      return .mk (.restricted application (.allows limit)) location origin none
    if kind == "isolated" then return .mk (.isolated application) location origin none
    if kind == "workerSafe" then return .mk (.workerSafe application) location origin none
    -- The wire intentionally hides this selected body's private goal. Keep
    -- its reported call opaque; it must never become a property discharge.
    return .mk (.binding name types) location origin (some application)
  if kind == "binding" then
    requirementFields j ["kind","method","types"]
    let name : String <- field j "method"
    unless validName name do throw "invalid checked Core requirement method"
    let types <- requirementTypes j
    return .mk (.binding name types) location origin none
  if kind == "bytePlain" then
    requirementFields j ["kind","type"]
    let ty ← requirementType (← j.getObjVal? "type")
    return .mk (.bytePlain ty) location origin none
  let some property := requirementProperty kind
    | throw s!"unsupported checked Core requirement kind '{kind}'"
  requirementFields j (if kind == "dispose" then ["kind","type","ifFault"] else ["kind","type"])
  let ty <- requirementType (<- j.getObjVal? "type")
  if let some condition := optionalField j "ifFault" then
    let application <- requirementApplication condition
    return .mk (.disposeOnFault application ty) location origin none
  return .mk (.property property ty) location origin none

private def proc (j : Json) : Except String Procedure := do
  let rows : List Json ← field j "formals"
  let formals ← rows.mapM formal
  unless (formals.map (·.name)).Nodup do throw "duplicate Core formal name"
  let rawRequirements : List Json <- match optionalField j "requirements" with
    | none => pure []
    | some _ => field j "requirements"
  let requirements <- rawRequirements.mapM requirement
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
    deadlockFree := (← opt j "deadlockFree").getD false
    floatParam? := family }

def nominalOfJson (j : Json) : Except String Nominal := do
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
    if hostView && (!validName name || f != Json.mkObj [("name",toJson name),("ty",typeJson ty)]) then
      throw s!"malformed or unsupported host field metadata: {name}"
    pure ({name,ty} : Core.Declarations.ReadableField)
  if hostView && !(readFields.map (·.name)).Nodup then throw "duplicate host field name"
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
    hostView }

def Catalog.ofJson (j : Json) : Except String Catalog := do
  let ps : List Json ← field j "procedures"
  let ns : List Json ← field j "nominals"
  let mut c : Catalog := {}
  for row in ps do
    let name : String ← field row "name"
    if c.procedures.contains name || c.procedureErrors.contains name then throw s!"ambiguous Core procedure: {name}"
    match proc row with
    | .ok p => c := {c with procedures := c.procedures.insert name p}
    | .error why => c := {c with procedureErrors := c.procedureErrors.insert name why}
  for row in ns do
    let name : String ← field row "name"
    unless validName name do throw "host schemas require nonempty Core declaration names"
    if c.nominals.contains name || c.nominalErrors.contains name then throw s!"ambiguous Core nominal: {name}"
    c := {c with nominalOrder := c.nominalOrder.push name}
    match nominalOfJson row with
    | .ok n => c := {c with nominals := c.nominals.insert name n}
    | .error why => c := {c with nominalErrors := c.nominalErrors.insert name why}
  return c

end Vive.Surface.Provider
