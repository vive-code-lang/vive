import Vive.Core.Check.ByteMap
import Vive.Core.Check.Operands
import Vive.Core.Check.Parameters
import Vive.Core.Check.SlotDeclarations
import Vive.Core.Foreign
import Vive.Core.TypeGrowth

/-! Check record layouts and procedure declarations before resolving instruction bodies. -/
namespace Vive.Core

open Check

private partial def recordDeps : Ty → List String
  | .named n args => n :: args.flatMap recordDeps
  | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e
  | _ => []

/-- Size dependencies of one field. An inline generic record needs the size
    only of the arguments it actually stores inline. -/
private partial def inlineParams (known : List (String × List Bool)) : Ty → Option (List String)
  | .var n => some [n]
  | .named name args => do
    let needed ← known.lookup name
    return (← (needed.zip args).mapM fun (uses,arg) => if uses then inlineParams known arg else some []).flatten
  | .ref e | .slice e => inlineParams known e
  | _ => some []

private def orderRecords {α} (records : List Record)
    (classify : List (String × α) → Record → Option α) : Result (List Record) := do
  let mut sorted : List Record := []
  let mut known := []
  let mut pending := records
  for _ in [:records.length] do
    if pending.isEmpty then break
    let candidates := pending.map fun r => (r,classify known r)
    let ready := candidates.filterMap fun (r,shape) => shape.map (r,·)
    if ready.isEmpty then throw s!"cyclic record layout: {String.intercalate ", " (pending.map (·.name))}"
    sorted := sorted ++ ready.map (·.1)
    known := (ready.map fun (r,shape) => (r.name,shape)) ++ known
    pending := candidates.filterMap fun (r,shape) => if shape.isNone then some r else none
  return sorted

private partial def fieldInstances (p : Program) (caller : String) (edges : List TypeGrowth.Edge) : Ty → List TypeGrowth.Edge
  | .named name args =>
    let params := (p.records.find? (·.name == name)).map Record.params
    let edges := TypeGrowth.add edges caller name (params.getD []) args
    args.foldl (fieldInstances p caller) edges
  | .buf e | .slots e | .compact e | .ref e | .slice e => fieldInstances p caller edges e
  | _ => edges

private def checkHostKind (p : Program) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← Check.findRecord p name
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

private def checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  for r in p.records do
    if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
    checkParams r.params
    if r.isHostView && !r.params.isEmpty then throw "a host record has no type parameters"
    if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
      throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
    if let some root := r.anchor then
      unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
      match root with
      | .slice elem => validTy p r.params false elem
      | .bytes | .mutbytes => pure ()
      | _ => validTy p r.params false root
    unique s!"field in '{r.name}'" (r.fields.map (·.name))
    if r.anchorField.isSome then
      let [inner] := r.fields | throw "a scoped projection requires one nested position"
      unless r.readableFields.isEmpty do throw "a nested position cannot be exposed as a borrowed field"
      let some (_, field) := r.rootProjection? p.records | throw "unknown or private scoped projection"
      unless inner.ty.scopeRoot? p.records == some field.ty do
        throw "nested position must be scoped to the declared field type"
    if r.pairedFields.isSome then
      unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
        throw "a paired position must be private with unexposed fields"
      unless (r.pairRoots? p.records (r.params.map Ty.var)).isSome do
        throw "a paired record requires two distinct fields with single scoped roots"
    for f in r.fields do
      let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
      let position := r.anchorField.isSome || role || r.hasSameRootMember p.records
      let validate := if r.isHostView then
        match f.ty with
        | .word | .boolean => pure ()
        | .host kind => checkHostKind p kind
        | _ => throw "host fields must refer to declared records, supported slices or scalars"
        else if !r.cases.isEmpty && r.anchor.isSome then
          match f.ty with
          | .ref t | .slice t => validTy p r.params false t
          | t => do
            if let some roots := t.scopedRoots? p.records then
              let .single root := roots | throw "a stored position needs each of its exact roots"
              unless some root == r.anchor do throw "a stored position must share the variant's exact root type"
            validTy p r.params true t
        else validTy p r.params position f.ty
      atSource (f.location.getD s!"{r.name}.{f.name}") validate
  -- Keep ordinary declarations in their existing dependency order. Only an
  -- ownership cycle needs separate layout and specialization checks.
  let fullOrder := orderRecords p.records fun (known : List (String × Unit)) r =>
    if r.fields.all (fun f => (recordDeps f.ty).all (fun n => (known.lookup n).isSome)) then some () else none
  if let .ok sorted := fullOrder then return sorted
  let sorted ← orderRecords p.records fun known r => do
    let fields ← r.fields.mapM fun f => inlineParams known f.ty
    return r.params.map fields.flatten.contains
  let edges := p.records.foldl (fun acc r =>
    r.fields.foldl (fun acc f => fieldInstances p r.name acc f.ty) acc) []
  TypeGrowth.check edges
  return sorted

private def checkDecl (p : Program) (d : Proc) (concreteImage : Bool) : Result Unit := do
  checkParams d.params
  unique "type constraint" (d.keyParams ++ d.orderParams)
  for n in d.keyParams ++ d.orderParams do
    unless d.params.contains n do throw s!"unknown constrained type parameter '{n}'"
  unique "slot name" (d.slots.map (·.name))
  checkSlotDeclarations p d
  for names in [d.yes, d.no] do
    unique "argument in return signature" names
    for name in names do
      unless d.args.any (·.name == name) do throw s!"unknown return argument '{name}'"
  for s in d.args do
    if !s.live && s.ty.isHostBorrow && (d.liveOnExit true s || d.liveOnExit false s) then
      throw "borrowed host values cannot escape as results"
  unique "label" (d.labels.map Prod.fst)
  for (name, pc) in d.labels do
    unless pc < d.body.size do throw s!"label '{name}' has no instruction"
  if d.nativeLeaf matches some (.linked _) then
    unless concreteImage do throw "linked workers are issued after source admission"
    return
  if let some (.assembly variants) := d.nativeLeaf then
    unless d.foreignMode == .noescape do throw "assembly leaves require call-scoped byte views and words"
    Foreign.checkShape d p.records
    unless d.args.all (fun s => d.liveOnExit false s == s.live && (s.live || d.liveOnExit true s)) do
      throw "assembly refusal must preserve inputs and success must publish each fresh word"
    let names := d.args.flatMap fun s => if s.ty.isByteView then [s.name, s.name ++ "_len"] else [s.name]
    unless names.all (fun n => Vive.Identifier.valid n) && names.eraseDups.length == names.length do
      throw "assembly operand names must be distinct register identifiers"
    for v in variants do
      let operands := v.instructions.toList.flatMap (fun line => Assembly.operands line.toList)
      if let some unknown := operands.find? (!names.contains ·) then throw s!"unknown assembly operand '{unknown}'"
      for s in d.args do
        if !s.live && !operands.contains s.name then throw s!"assembly output '{s.name}' needs an operand"
  else if let some (.ambient op) := d.nativeLeaf then
    let slots := d.args.map fun s => (s.ty, s.live, d.liveOnExit true s, d.liveOnExit false s)
    unless slots == (op.inputs.map fun t => (t,true,true,true)) ++ [(op.result,false,true,false)] do
      throw "invalid ambient floating instruction signature"
  else if let some symbol := d.foreignSymbol then
    Foreign.checkDeclaration d symbol p.records
  else if d.isMethod then
    if d.params.isEmpty || d.floatFamily then throw "a method needs a nominal policy type parameter"
  else if d.body.isEmpty then throw "empty procedure"

def Check.checkDeclarations (p : Program) (localBodies : Option (List Proc) := none) (concreteImage := false) : Result (List Record) := do
  let records ← checkRecords p
  for r in records do
    for use in r.derives do
      unless ((Ty.named r.name (r.params.map Ty.var)).useParams records use).isSome do
        throw s!"'{r.name}' cannot derive {repr use} from its fields"
  for d in localBodies.getD p.procs do
    if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
    atSource d.location (checkDecl p d concreteImage)
    for s in d.slots do
      let validate := match s.ty with
        | .host kind => checkHostKind p kind
        | .span | .bytes | .mutbytes => pure ()
        | .ref t | .slice t => validTy p d.params false t
        | t => validTy p d.params true t
      atSource (s.location.getD d.location) validate
  return records

end Vive.Core
