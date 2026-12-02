import Vive.Core.Requirements.Structural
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
  | .view _ e | .array _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => recordDeps e
  | _ => []

/-- Stable dependency levels reproduce declaration order within each ready batch. -/
private def declarationOrder (records : List Record) : Option (List Record) := Id.run do
  let rows := records.toArray
  let ids := Std.HashMap.ofList ((records.map (·.name)).zipIdx)
  let mut users : Array (List Nat) := Array.replicate rows.size []
  let mut counts := Array.replicate rows.size 0
  let mut ready := #[]
  for h : i in [:rows.size] do
    let deps := rows[i].fields.flatMap (fun f => recordDeps f.ty)
    for name in deps do
      let some j := ids[name]? | return none
      users := users.modify j (i :: ·)
    counts := counts.set! i deps.length
    if deps.isEmpty then ready := ready.push i
  let mut rank := Array.replicate rows.size 0
  let mut head := 0
  while head < ready.size do
    let i := ready[head]!
    head := head+1
    for j in users[i]! do
      counts := counts.modify j (·-1)
      rank := rank.modify j (max (rank[i]!+1))
      if counts[j]! == 0 then ready := ready.push j
  if ready.size != rows.size then return none
  let mut levels : Array (List Record) := Array.replicate rows.size []
  for (r,i) in records.zipIdx do levels := levels.modify rank[i]! (r :: ·)
  return some (levels.toList.flatMap List.reverse)

/-- Size dependencies of one field. An inline generic record needs the size
    only of the arguments it actually stores inline. -/
private partial def inlineParams (known : Std.HashMap String (List Bool)) : Ty → Except String (List String)
  | .var n => pure [n]
  | .named name args => do
    let some needed := known[name]? | throw name
    return (← (needed.zip args).mapM fun (uses,arg) => if uses then inlineParams known arg else pure []).flatten
  | .array _ e | .ref e | .slice e => inlineParams known e
  | _ => pure []

/-- A layout suspends on its first unresolved inline prerequisite. Providers
    wake only their waiting declarations, at the next dependency level. -/
private def inlineOrder (records : List Record) : Result (List Record) := do
  let rows := records.toArray
  let mut pending := Array.range rows.size
  let mut known : Std.HashMap String (List Bool) := {}
  let mut waiting : Std.HashMap String (List Nat) := {}
  let mut sorted := #[]
  while !pending.isEmpty do
    let mut ready := #[]
    for i in pending do
      let r := rows[i]!
      match r.fields.mapM (inlineParams known ·.ty) with
      | .error name => waiting := waiting.alter name fun ws => some (i :: ws.getD [])
      | .ok fields =>
        let used := Std.HashSet.ofList fields.flatten
        ready := ready.push (r,r.params.map used.contains)
    let mut next := #[]
    for (r,shape) in ready do
      sorted := sorted.push r
      known := known.insert r.name shape
      for i in waiting.getD r.name [] do next := next.push i
      waiting := waiting.erase r.name
    pending := next.qsort (· < ·)
  unless sorted.size == rows.size do
    let blocked := records.filter fun r => !known.contains r.name
    throw s!"cyclic record layout: {String.intercalate ", " (blocked.map (·.name))}"
  return sorted.toList

private partial def fieldInstances (records : Std.HashMap String Record) (caller : String) (edges : List TypeGrowth.Edge) : Ty → List TypeGrowth.Edge
  | .named name args =>
    let params := (records[name]?).map Record.params
    let edges := TypeGrowth.add edges caller name (params.getD []) args
    args.foldl (fieldInstances records caller) edges
  | .view _ e | .array _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => fieldInstances records caller edges e
  | _ => edges

private def checkHostKind (p : Program) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← Check.findRecord p name
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

private def checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  let names := Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  let find := fun n => names[n]?.elim (.error s!"unknown record '{n}'") .ok
  for r in p.records do
    if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
    checkParams r.params
    if r.isHostView && !r.params.isEmpty then throw "a host record has no type parameters"
    if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
      throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
    if let some root := r.anchor then
      unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
      match root with
      | .slice elem => validType find r.params false elem
      | .bytes | .mutbytes => pure ()
      | _ => validType find r.params false root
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
      let position := r.anchorField.isSome || role || r.sameRootField p.records f
      let validate := if r.isHostView then
        match f.ty with
        | .word | .boolean => pure ()
        | .host kind => checkHostKind p kind
        | _ => throw "host fields must refer to declared records, supported slices or scalars"
        else if r.anchor.isSome then
          match f.ty with
          | .bytes => pure ()
          | .ref t | .slice t => validType find r.params false t
          | t => do
            if !r.cases.isEmpty then
              if let some roots := t.scopedRoots? p.records then
                let .single root := roots | throw "a stored position needs each of its exact roots"
                unless some root == r.anchor do throw "a stored position must share the variant's exact root type"
            validType find r.params (position || !r.cases.isEmpty) t
        else validType find r.params position f.ty
      atSource (f.location.getD s!"{r.name}.{f.name}") validate
  -- Keep ordinary declarations in their existing dependency order. Only an
  -- ownership cycle needs separate layout and specialization checks.
  if let some sorted := declarationOrder p.records then return sorted
  let sorted ← inlineOrder p.records
  let edges := p.records.foldl (fun acc r =>
    r.fields.foldl (fun acc f => fieldInstances names r.name acc f.ty) acc) []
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
    unless d.isPrivate && d.foreignMode == .noescape do throw "assembly requires a private leaf with call-scoped byte views and words"
    Foreign.checkShape d p.records
    unless d.args.all (fun s => d.liveOnExit false s == s.live && (s.live || d.liveOnExit true s)) do
      throw "assembly refusal must preserve inputs and success must publish each fresh word"
    let names := d.args.flatMap fun s => if s.ty.isByteView then [s.name, s.name ++ "_len"] else [s.name]
    unless names.all (fun n => Vive.Identifier.valid n) && Vive.allDistinct names do
      throw "assembly operand names must be distinct register identifiers"
    for v in variants do
      let operands := v.instructions.toList.flatMap (fun line => Assembly.operands line.toList)
      if let some unknown := operands.find? (!names.contains ·) then throw s!"unknown assembly operand '{unknown}'"
      for s in d.args do
        if !s.live && !operands.contains s.name then throw s!"assembly output '{s.name}' needs an operand"
  else if let some (.ambient op) := d.nativeLeaf then
    let slots := d.args.map fun s => (s.ty, s.live, d.liveOnExit true s, d.liveOnExit false s)
    let outputs := (← op.outputs).map fun ty => (ty,false,true,false)
    unless slots == ((← op.inputs).map fun t => (t,true,true,true)) ++ outputs do
      throw "invalid ambient floating instruction signature"
  else if let some symbol := d.foreignSymbol then
    Foreign.checkDeclaration d symbol p.records
    if let some (name,types) := d.callback then
      let target ← findProc p name
      types.forM (validTy p d.params false)
      Requirements.checkArguments p.records target (target.params.zip types)
      Foreign.checkCallback d target types p.records
  else if d.isMethod then
    if d.params.isEmpty || d.floatFamily then throw "a method needs a nominal policy type parameter"
  else if d.body.isEmpty then throw "empty procedure"

def Check.checkDeclarations (p : Program) (localBodies : Option (List Proc) := none) (concreteImage := false) : Result (List Record) := do
  let records ← checkRecords p
  for r in records do
    if let some a := r.allocator then
      unless Foreign.isCSymbol a.allocate && Foreign.isCSymbol a.release && a.allocate != a.release do
        throw s!"'{r.name}': allocator needs distinct allocation and release symbols valid in C"
    if !r.vtable.isEmpty then
      unique "interface member" (r.vtable.map Prod.fst)
      for (member,slots) in r.vtable do
        unless Identifier.valid member do throw s!"invalid open interface method name '{member}'"
        for (ty,live) in slots do
          if ty.isBorrowed && !live then throw s!"'{member}': foreign loans must remain live on both exits"
          let obj := match ty with | .ref e | .slice e => e | t => t
          unless ty.isByteView do
            validTy p [] false obj
            discard <| ObjectShape.ofType records obj
    if r.reprC then
      if r.isPrivate || r.isScoped || r.isResource then
        throw s!"'{r.name}': repr C requires a public ordinary product"
      discard <| ObjectShape.ofType records (.named r.name (r.params.map Ty.var))
    for use in r.derives do
      unless ((Ty.named r.name (r.params.map Ty.var)).useParams records use).isSome do
        throw s!"'{r.name}' cannot derive {repr use} from its fields"
  let declarations := localBodies.getD p.procs
  if let some instances := ObjectShape.instances? records then
    let roots := records.flatMap (fun r => r.fields.map (·.ty)) ++
      declarations.flatMap (fun d => d.slots.map (·.ty))
    for t in ← instances roots do
      discard <| (ObjectShape.ofType records t).mapError fun e => s!"{t.spelling}: {e}"
  for d in declarations do
    if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
    atSource d.location (checkDecl p d concreteImage)
    for s in d.slots do
      let validate := match s.ty with
        | .host kind => checkHostKind p kind
        | .span | .bytes | .mutbytes => pure ()
        | .view _ t => do
          validTy p d.params false t
          discard <| ObjectShape.ofType p.records t
        | .ref t | .slice t => validTy p d.params false t
        | t => validTy p d.params true t
      atSource (s.location.getD d.location) validate
  return records

end Vive.Core
