import Vive.Core.Keys.Kind
import Vive.Frontend

/-! Specialize the Vive key library and derive concrete record traversal.
    Every resulting body uses ordinary instructions and the usual checker. -/
namespace Vive.Core.Keys

private abbrev Block := String × List (List String)

private def slot (name : String) (ty : Ty) (live := false) : Slot :=
  { name, ty, live }

private def procedure (name origin : String) (args locals : List Slot)
    (returns : List String) (blocks : List Block) : Proc := Id.run do
  let mut body : Array Line := #[]
  let mut labels := []
  for (label, lines) in blocks do
    labels := labels ++ [(label, body.size)]
    for words in lines do
      body := body.push {
        location := s!"{name}:{body.size + 1}", words,
        resolvedCall := if words.head? == some "call" then some [] else none }
  return { name, params := [], args, locals, yes := returns, no := returns,
           labels, body, location := name, origin }

private def call (callee : String) (args : List String) (failure : String) : List String :=
  ["call", callee] ++ args ++ ["else", failure]

/-- Capturing the source keeps parsing inside the first request for key procedures. -/
private def library (source : String) : Thunk (Result Program) := Thunk.mk fun _ =>
  (·.program) <$> Vive.Frontend.fromFiles {texts := [("std/structural_keys.vive", source)]}

private def template (library : Program) (which : String) : Result Proc :=
  (library.procs.find? (·.name == which)).elim
    (.error s!"missing structural key template '{which}'") .ok

private def callees (p : Proc) := p.body.toList.filterMap fun line => match line.words with
  | "call" :: name :: _ => some name
  | _ => none

private def bindCalls (p : Proc) (bind : String → List String → Result (List String)) : Result Proc := do
  let body ← p.body.mapM fun line => do
    let "call" :: name :: args := line.words | return line
    return {line with words := "call" :: (← bind name args)}
  return {p with body}

private partial def includeHelper (library : Program) (seen : List Proc) (callee : String) : Result (List Proc) := do
  if seen.any (·.name == callee) then return seen
  let p ← template library callee
  (callees p).foldlM (includeHelper library) (p :: seen)

private def specialize (source : Proc) (kind : Kind) (ty : Ty) (origin : String)
    (name : Kind → Ty → String) : Proc :=
  { source with
    name := name kind ty
    origin := origin
    isPrivate := false }

private def record (records : List Record) (ty : Ty) (ordered := false) : Result (String × List Field) := do
  let .named name args := ty | throw s!"not a structural key record: {ty.spelling}"
  let some r := records.find? (·.name == name) | throw s!"unknown key record '{name}'"
  return (r.origin, if ordered then r.orderFieldsAt args else r.fieldsAt args)

private def fold (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let args := [slot "key" ty true, slot "state" .word true]
  let returns := ["key", "state"]
  match ty with
  | .word =>
    return specialize (← template library "fold_word") .fold ty "" name
  | .owner =>
    return specialize (← template library "fold_owner") .fold ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let locals := fields.zipIdx.map fun (f, i) => slot s!"field{i}" f.ty
    let names := locals.map (·.name)
    let calls := (fields.zip names).map fun (f, localName) =>
      call (name .fold f.ty) [localName, "state"] "fault"
    return procedure (name .fold ty) origin args locals returns [
      ("entry", [["unpack", "key"] ++ names] ++ calls ++
        [["pack", "key"] ++ names, ["return", "ok"]]),
      ("fault", [["fault"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def hash (recipe : Proc) (helperName : String → String) (origin : String) (ty : Ty)
    (borrowed : Bool) (name : Kind → Ty → String) : Result Proc := do
  let kind := if borrowed then Kind.hashRef else .hash
  let foldKind := if borrowed then Kind.foldRef else .fold
  let p := specialize recipe kind ty origin name
  let p := {p with args := p.args.modify 0 fun key => {key with ty := if borrowed then .ref ty else ty}}
  -- A read-only hash is total. An owned traversal faults if a stage refuses its key.
  let fault := "hash refusal"  -- A source label is one token.
  let p ← bindCalls p fun callee operands => do
    let target := if callee == "fold_word" then name foldKind ty else helperName callee
    let (args, exits) := operands.span (· != "->")
    let ["->", yes, no] := exits | throw "a structural hash stage must name both exits"
    return target :: args ++ ["->", yes, if borrowed then no else fault]
  if borrowed then return p
  return {p with
    labels := p.labels ++ [(fault, p.body.size)]
    body := p.body.push {location := p.location, words := ["fault"]}}

private def foldRef (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  match ty with
  | .word => return specialize (← template library "fold_ref_word") .foldRef ty "" name
  | .owner => return specialize (← template library "fold_ref_owner") .foldRef ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let mut locals := []
    let mut blocks := []
    for (f, i) in fields.zipIdx do
      let field := s!"field{i}"
      let release := s!"release{i}"
      locals := locals ++ [slot field (.ref f.ty)]
      blocks := blocks ++ [(s!"read{i}", [["ref.field", field, "key", f.name],
        ["call", name .foldRef f.ty, field, "state", "->", release, release]]),
        (release, [["drop", field]])]
    return procedure (name .foldRef ty) origin [slot "key" (.ref ty) true, slot "state" .word true]
      locals ["key", "state"] (blocks ++ [("done", [["return", "ok"]])])
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def equal (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let args := [slot "left" ty true, slot "right" ty true]
  let returns := ["left", "right"]
  match ty with
  | .word =>
    return specialize (← template library "equal_word") .equal ty "" name
  | .owner =>
    return specialize (← template library "equal_owner") .equal ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let left := fields.zipIdx.map fun (f, i) => slot s!"left{i}" f.ty
    let right := fields.zipIdx.map fun (f, i) => slot s!"right{i}" f.ty
    let leftNames := left.map (·.name)
    let rightNames := right.map (·.name)
    let restore := [["pack", "left"] ++ leftNames, ["pack", "right"] ++ rightNames]
    let calls := ((fields.zip leftNames).zip rightNames).map fun ((f, a), b) =>
      call (name .equal f.ty) [a, b] "different"
    return procedure (name .equal ty) origin args (left ++ right) returns [
      ("entry", [["unpack", "left"] ++ leftNames, ["unpack", "right"] ++ rightNames] ++
        calls ++ restore ++ [["return", "ok"]]),
      ("different", restore ++ [["return", "err"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def compareKeys (library : Program) (records : List Record) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  match ty with
  | .word => return specialize (← template library "compare_word") .compare ty "" name
  | .owner => return specialize (← template library "compare_owner") .compare ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty
    let args := [slot "left" ty true, slot "right" ty true, slot "order" .word true]
    let left := fields.zipIdx.map fun (f,i) => slot s!"left{i}" f.ty
    let right := fields.zipIdx.map fun (f,i) => slot s!"right{i}" f.ty
    let leftNames := left.map (·.name)
    let rightNames := right.map (·.name)
    let mut body := [["unpack", "left"] ++ leftNames, ["unpack", "right"] ++ rightNames, ["set", "order", "1"]]
    for ((f, a), b) in (fields.zip leftNames).zip rightNames do
      body := body ++ [call (name .compare f.ty) [a, b, "order"] "fault", ["eq", "order", "1", "else", "done"]]
    return procedure (name .compare ty) origin args (left ++ right) ["left", "right", "order"] [
      ("entry", body), ("done", [["pack", "left"] ++ leftNames, ["pack", "right"] ++ rightNames, ["return", "ok"]]),
      ("fault", [["fault"]])]
  | _ => throw s!"not a structural key type: {ty.spelling}"

private def relateRefs (library : Program) (records : List Record) (relation : RefRelation) (ty : Ty)
    (name : Kind → Ty → String) : Result Proc := do
  let kind := Kind.ofRef relation
  let stem := if relation == .equal then "equal_ref_" else "compare_ref_"
  match ty with
  | .word => return specialize (← template library (stem ++ "word")) kind ty "" name
  | .owner => return specialize (← template library (stem ++ "owner")) kind ty "" name
  | .named .. =>
    let (origin, fields) ← record records ty (relation == .compare)
    let args := [slot "left" (.ref ty) true, slot "right" (.ref ty) true, slot "order" .word true]
    let mut blocks : List Block := [("entry", [["set", "order", "1"]])]
    let mut locals := []
    for (f,i) in fields.zipIdx do
      let a := s!"a{i}"; let b := s!"b{i}"; let release := s!"release{i}"
      locals := locals ++ [slot a (.ref f.ty), slot b (.ref f.ty)]
      blocks := blocks ++ [(s!"field{i}", [["ref.field", a, "left", f.name], ["ref.field", b, "right", f.name],
        ["call", name kind f.ty, a, b, "order", "->", release, release]]),
        (release, [["drop", b], ["drop", a], ["eq", "order", "1", "else", "done"]])]
    return procedure (name kind ty) origin args locals ["left", "right", "order"]
      (blocks ++ [("done", [["return", "ok"]])])
  | _ => throw s!"not a structural key type: {ty.spelling}"

/-- Octet recipes widen their operands before reusing the checked word
    operations. Hash initialization and finalization remain shared. -/
private def octetRecipe : Kind → Option String
  | .fold => some "fold_u8" | .foldRef => some "fold_ref_u8"
  | .equal => some "equal_u8" | .compare => some "compare_u8"
  | .equalRef => some "equal_ref_u8" | .compareRef => some "compare_ref_u8"
  | _ => none

private def generateFrom (library : Thunk (Result Program)) (records : List Record) (requests : List (Kind × Ty)) (name : Kind → Ty → String)
    (helperName : String → String) : Result (List Proc) := do
  if requests.isEmpty then return []
  let library ← library.get
  let pipeline := template library "structural_hash_pipeline"
  let entries ← requests.mapM fun (kind,t) => do
    if t == .octet then
      if let some recipe := octetRecipe kind then
        let src ← template library recipe
        let atom := specialize src kind t "" name
        let bound ← bindCalls atom fun callee operands => pure (helperName callee :: operands)
        return (bound, callees src)
    let proc ← match kind with
    | .hash | .hashRef =>
      let origin ← match t with | .named .. => pure (← record records t).1 | _ => pure ""
      hash (← pipeline) helperName origin t (kind == .hashRef) name
    | .fold => fold library records t name
    | .foldRef => foldRef library records t name
    | .equal => equal library records t name
    | .compare => compareKeys library records t name
    | .equalRef => relateRefs library records .equal t name
    | .compareRef => relateRefs library records .compare t name
    return (proc, [])
  let (derived, dependencies) := entries.unzip
  let hashing := requests.any fun (kind,_) => kind == .hash || kind == .hashRef
  let roots ← if hashing then pure ((callees (← pipeline)).filter (· != "fold_word")) else pure []
  let helpers ← (roots ++ dependencies.flatten).foldlM (includeHelper library) []
  let linked ← helpers.mapM fun p => do
    let bound ← bindCalls p fun callee operands => pure (helperName callee :: operands)
    return {bound with name := helperName p.name, isPrivate := false}
  return derived ++ linked

/-- Generate the concrete key closure in its supplied dependency order. -/
def generate (records : List Record) (requests : List (Kind × Ty)) (name : Kind → Ty → String)
    (helperName : String → String) : Result (List Proc) :=
  generateFrom (library (include_str "../../std/structural_keys.vive")) records requests name helperName

end Vive.Core.Keys
