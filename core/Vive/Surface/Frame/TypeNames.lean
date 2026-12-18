-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.TypeNames.Scope
import Vive.Surface.Frame.Family.Integer
import Vive.Surface.Lexer.ASCII
import Vive.Core.Aliases
import Vive.Identifier.Qualified
import Vive.Source.Delimited
import Vive.Source.Exports.Data
import Vive.Source.Syntax
import Vive.Source.Targets
import Vive.Source.LayoutQuery

namespace Vive.Surface.Frame

namespace TypeNames

def lookup? (s : TypeNames) (name : String) := s.bindings[name]?

/-- A free type cannot name an entry file's unrelated nominal. -/
def variable? (name : String) : Option String :=
  if Identifier.valid name true then some (Core.TypeExpr.parameterPrefix ++ name) else none

/-- A descriptor or code family can share the spelling of a built-in type. -/
def nominal? (s : TypeNames) (name : String) :=
  let key := s.lookup? name <|> if !s.entryTypes.isEmpty && s.entryTypes.contains name then variable? name else none
  key.filter fun _ => !Core.reservedTypeName name

def getD (s : TypeNames) (name fallback : String) := (s.lookup? name).getD fallback

open Lexer (ascii) in
@[inline] def countOperator (b : UInt8) :=
  b == ascii '+' || b == ascii '-' || b == ascii '*' || b == ascii '/' || b == ascii '%'

private inductive Notation where | spelling | count | label

open Lexer (ascii byteAt digit) in
/-- Physical headers start before the first type. A colon opens the
    type again after a lender list, where `&` separates origins. -/
@[inline] private def usesNotation (ty : String) (row : Bool)
    (start stop : Nat) (fits : stop ≤ ty.utf8ByteSize) (skip := row) :=
  Text.walkBytes ty stop fits
    (fun i state b =>
      if state matches .label then false
      else if b == ascii '&' || b == ascii '[' || b == ascii '(' || (b == ascii '`' && byteAt ty (i-1) != ascii '#') then true
      else (state matches .count) && (row && countOperator b ||
        ((b == ascii 'x' || b == ascii 'b' || b == ascii '_') && digit (byteAt ty (i-1)))))
    (fun state b =>
      if state matches .label then if b == ascii ':' then .spelling else .label
      else if row && b == ascii '@' then .label
      else if b == ascii '<' || b == ascii ',' ||
          ((state matches .count) && (digit b || b == ascii '-' || b <= ascii ' ')) then .count
      else .spelling)
    (fun _ _ => true) (fun _ _ => false) start (if row && skip then Notation.label else .spelling)

def hasNotation (ty : String) := usesNotation ty false 0 _ (Nat.le_refl _)

def hasSlotNotation (s : Substring) (skip := true) :=
  usesNotation s.str true s.startPos.byteIdx _ (Nat.min_le_right s.stopPos.byteIdx _) skip

/-- Check the written primitive before applying an endpoint's outer sign. -/
def typedBound? (text : String) : Option Int := do
  let (name,digits) ← Text.splitFirst? text '('
  let neg := name.front == '-'
  let name := (name.drop neg.toNat).trim
  guard (!name.isEmpty)
  let n ← primitiveCell? (name ++ "(" ++ digits)
  return if neg then -n else n

private def arrayType (item width : String) : String :=
  let count := (primitiveCell? width).elim (number.decimal width) toString
  "array<" ++ item ++ "," ++ count ++ ">"

/-- A prefix loan borrows the complete following type. A trailing dimension
    wraps the type before it, including any earlier dimensions. -/
private def explicitType : Nat → String → String
  | 0, ty => ty
  | fuel+1, ty => Id.run do
    if ty.front.isDigit then return number.decimal ty
    if ty.front == '-' && ty.back != ')' then return "-" ++ number.decimal (ty.drop 1).trimLeft
    if !hasNotation ty then return ty
    if ty.startsWith "&" then return "ref<" ++ explicitType fuel (ty.drop 1) ++ ">"
    if ty.endsWith "]" then
      let openType := ty.toSubstring.dropRight 1
      let width := (openType.takeRightWhile (· != '[')).toString
      let item := explicitType fuel (openType.dropRight (width.length+1)).toString
      let width := width.trim
      if width.isEmpty then return "slice<" ++ item ++ ">"
      return arrayType item width
    let raw := ty.takeWhile (· != '<')
    let head := if raw.contains '`' && !raw.contains ':' then ".".intercalate ((raw.splitOn ".").map Source.memberName) else raw
    if raw == ty then return (typedBound? ty).elim head toString
    let .ok args := Core.TypeExpr.applicationArgs ty raw | return ty
    if head == "array" then
      if let [item,width] := args then return arrayType (explicitType fuel item) width
    return head ++ "<" ++ String.intercalate "," (args.map (explicitType fuel)) ++ ">"

/-- A result origin belongs to the outermost loan. -/
def expandNotation (ty : String) : String := Id.run do
  if !hasNotation ty then return ty
  let value := ty.takeWhile (· != '@')
  return explicitType value.length value ++ ty.drop value.length

/-- Nominal declarations after lowering packed headers. -/
abbrev dataKinds := ["type","domain","record","variant","resource","host","opaque","bytefields"]

def declaredName? (kind name : String) : Option String := do
  guard (dataKinds.contains kind)
  return if kind == "domain" then name.takeWhile (· != '=') else Source.Targets.name name

def declared? (d : Source.Declaration) : Option String := do
  let (_,_,kind :: name :: _) := Source.recordModifiers d.header.words | none
  declaredName? kind name

def erase (s : TypeNames) (name : String) : TypeNames :=
  {s with bindings := s.bindings.erase name, entryTypes := s.entryTypes.erase name}

/-- Protect declared names hidden by the active procedure. -/
def captures (params : List String) (known : String → Bool) : TypeNames :=
  params.foldl (fun s n => if known n then s.insert n (Core.TypeExpr.nominalPrefix ++ n) else s) {}

def spelling (s : TypeNames) (ty : Core.Ty) :=
  if s.isEmpty then ty.spelling else
    let name := fun n => s.getD n n
    ty.spell {nominal := name, integer := fun d => d.name?.elim d.spelling name}

/-- The parameters of a stored declaration are local to that declaration. -/
def under (s : TypeNames) (params : List String) :=
  if s.isEmpty then s else params.foldl erase s

def parameters (name : String) :=
  if name.contains '<' then (Core.declaredProc name).toOption.elim [] (·.params) else []

def shadow (env : TypeNames) (name : String) :=
  if env.isEmpty then env else env.under (parameters name)

/-- Physical rows retain spaces around arithmetic, while the token reader
    joins spellings. Never fuse two names or digits across a gap. -/
private def countSpelling (expression : String) : String := Id.run do
  if !expression.any Char.isWhitespace then return expression
  let delimiter := fun c => c matches '(' | ')' | '+' | '-' | '*' | '/' | '%'
  let mut result := ""
  for part in expression.split Char.isWhitespace do
    if part.isEmpty then continue
    if !result.isEmpty && !delimiter result.back && !delimiter part.front then return expression
    result := result ++ part
  return result

/-- Keep a length in the array argument namespace, separate from type paths. -/
def dimensionKey (expression : String) := "array," ++ countSpelling expression

@[inline] private def atomChar (c : Char) := Core.TypeExpr.plain c && c != '@'

/-- Visit type terms and dimension slots up to the loan origin.
    A built-in encoding under a byte constructor is already bound. -/
@[specialize] private def visitAtoms (ty : String)
    (visit : α → Nat → String → String → Bool → ForInStep α)
    (out : α) (start := 0) (arrays : List Bool := []) (carrier := "") : α :=
  let i := Text.scan ty atomChar start
  let last := i == ty.utf8ByteSize
  let raw := if last && start == 0 then ty else ty.extract ⟨start⟩ ⟨i⟩
  let name := raw.trim
  let c := if last then '@' else Text.scalarAt ty i
  let dim := c == '>' && arrays.head? == some true
  let encoded := c == '>' && (Core.TypeExpr.packed? carrier [.app name []]).isSome
  let step : ForInStep α := if raw.isEmpty || encoded || (c != '@' && !dim && name.contains ':') then .yield out
    else visit out start name raw dim
  match step with
  | .done result => result
  | .yield result =>
    if _more : i + 1 < ty.utf8ByteSize then
      if c == '@' then result else
      let array := name == "array"
      let arrays := if c == '<' && (array || !arrays.isEmpty) then array :: arrays
        else if c == '>' then arrays.drop 1 else arrays
      visitAtoms ty visit result (i + 1) arrays (if c == '<' then name else "")
    else result
termination_by ty.utf8ByteSize - start
decreasing_by
  have le : start ≤ Text.scan ty atomChar start := Text.skip_ge ty ty.endPos atomChar ⟨start⟩
  omega

def mentions (params : List String) (ty : String) :=
  if params.isEmpty then false else if ty.back != '>' then params.contains ty else
  visitAtoms ty (fun _ _ name _ dim => if !dim && params.contains name then .done true else .yield false) false

@[specialize] private def mapAtoms (env : TypeNames) (rename : String → String → String) (ty : String) : String :=
  let replace := fun (state : Nat × String) (start : Nat) (name raw : String) (dim : Bool) =>
    let value := if dim then env.getD (dimensionKey name) raw else rename name raw
    if value == raw then ForInStep.yield state else
    .yield (start + raw.utf8ByteSize,state.2 ++ ty.extract ⟨state.1⟩ ⟨start⟩ ++ value)
  let (end_,result) := visitAtoms ty replace (0,"")
  if end_ == 0 then ty else result ++ ty.extract ⟨end_⟩ ty.endPos

/-- Rename constructors without touching dimensions or place names. -/
@[inline] def mapConstructors (rename : String → String → String) (ty : String) :=
  mapAtoms {} rename ty

/-- Specialization renames type terms. Array extents, built-in byte
    formats and loan origins retain their written meaning. -/
def substitute (bindings : List (String × String)) (ty : String) : String :=
  if bindings.isEmpty then ty else
  if let some arg := bindings.lookup ty then arg else
  mapConstructors (fun n raw => (bindings.lookup n).getD raw) ty

/-- Keep bound parameters distinct from same-named declarations. -/
def markParameters (params : List String) (ty : String) :=
  if params.isEmpty then ty else mapConstructors (fun n raw =>
    if params.contains n then Core.TypeExpr.parameterPrefix ++ n else raw) (expandNotation ty)

/-- Substitute constructors, leaving place names after @ untouched. -/
def resolve (env : TypeNames) (ty : String) : String :=
  if env.isEmpty then ty else mapAtoms env (fun name raw => (env.nominal? name).getD raw) ty

/-- Name the whole type if selected, otherwise name its constructors in scope. -/
def visible (types : TypeNames) : String → String :=
  let names : TypeNames := {bindings := Source.preferredNames types.bindings}
  fun ty => (names.getD ty (names.resolve ty)).replace Core.TypeExpr.nominalPrefix ""

def captureName (env : TypeNames) (name raw : String) : String :=
  if Core.reservedTypeName name then raw else (env.lookup? name <|> variable? name).getD raw

def capture (env : TypeNames) (ty : String) : String :=
  mapAtoms env env.captureName ty

/-- A specialized argument can carry a nominal past its original binder.
    An inferred slot in a non-generic caller uses the declaration's name. -/
def storageName (params : List String) (ty : String) :=
  if params.isEmpty && ty.contains '#' then ty.replace Core.TypeExpr.nominalPrefix "" else ty

def shadowed? (ns : TypeBindings) (params : List String) (name : String) : Option String := do
  guard (params.contains name)
  let key ← ns[name]?
  return if key == name then Core.TypeExpr.nominalPrefix ++ name else key

def bindVariable (ns : TypeBindings) (params : List String) (name raw : String) : String :=
  match name.dropPrefix? Core.TypeExpr.parameterPrefix with
  | some v => if params.contains v.toString then v.toString else raw
  | none => (shadowed? ns params name).getD raw

def instantiate (ns : TypeBindings) (params : List String) (ty : String) : String :=
  if params.isEmpty || (ns.isEmpty && !ty.contains '#') then ty else
    mapAtoms {} (bindVariable ns params) ty

/-- Stored type names are declaration identities. A name missing from
    the defining file cannot fall through to a client alias. -/
def literal? (defining caller : TypeNames) (name : String) : Option String := do
  if Core.reservedTypeName name then return name
  if let some id := defining.lookup? name then return id
  guard ((caller.lookup? name).isNone)
  return defining.resolve name

/-- Type arguments have already been resolved at their own token sites. -/
@[inline] def headAt? (name : String) (select : String → Option String) : Option String :=
  if name.endsWith ">" then Source.Targets.mapName select name else select name

def annotation (env : TypeNames) (ty : String) :=
  env.resolve (expandNotation ty)

def call (env : TypeNames) (target : String) : String :=
  if env.isEmpty && !hasNotation target then target else
  let cut := Text.scan target (· != '<')
  if cut == target.utf8ByteSize then target else
  let args := target.extract ⟨cut⟩ target.endPos
  let resolved := env.annotation args
  if args == resolved then target else target.extract 0 ⟨cut⟩ ++ resolved

/-- Substitute the annotation after the first colon. Protocol states and
    unannotated places retain their spelling. -/
def mapSlot (typeName : String → String) (token : String) : String :=
  if token.front == '@' then token else
  match Source.annotation? token with
  | none => token
  | some (key,ty) =>
    let result := typeName ty
    if result == ty then token else key ++ ":" ++ result

/-- Bind the written type in the declaring procedure's nominal scope. -/
def slotType (env : TypeNames) (ty : String) : String :=
  if env.annotatedSlots then env.annotation ty else env.resolve ty

def slot (env : TypeNames) := mapSlot env.slotType

/-- In a procedure header, the exact annotation `vacant` specifies
    occupancy. Nested types and record fields use the nominal scope. -/
def procedureSlot (env : TypeNames) := mapSlot (fun ty => if ty == "vacant" then ty else env.slotType ty)

/-- A field operation selects its owner by type name. Layout operations
    take an entire type after the destination. -/
@[inline] def mapTypeOperands? (owner layout : String → String) (op : String) (args : List String) : Option (List String) := do
  if op == "field" then
    let dst :: src :: selector :: tail := args | none
    let (name,field) ← Identifier.qualified selector
    return dst :: src :: (owner name ++ "." ++ field) :: tail
  (Source.LayoutQuery.fromOp? op).map fun _ => match args with
    | dst :: ty :: tail => dst :: layout ty :: tail
    | _ => args

def typeOperands? (env : TypeNames) (op : String) (args : List String) :=
  let layout := fun ty =>
    let name := env.annotation ty
    if ty.front == '`' then SourceSlots.operandName name else name
  let owner := fun n =>
    let key := Source.labelPath n
    env.getD key key
  mapTypeOperands? owner layout op args

/-- Binding a procedure and rendering its source visit the same operands. -/
@[inline] def mapCoreWords (words : List String) (slots : List String → List String)
    (typed? : String → List String → Option (List String)) (target : String → String) :=
  match words with
  | "locals" :: xs => "locals" :: slots xs
  | words => Id.run do
    let (label,line) := Source.statement words
    if let op :: args := line then
      if let some bound := typed? op args then
        return (label.map (· ++ ":")).toList ++ op :: bound
    Source.Targets.mapApplications words (pure ∘ target)

def coreRow (types : TypeNames) (target : String → String) (l : Source.Line) : Source.Line :=
  {l with content := .text (mapCoreWords l.words (·.map types.slot) types.typeOperands? target)}

def coreBody (env : TypeNames) (d : Source.Declaration) : Source.Declaration := Id.run do
  if env.isEmpty then return d
  let some p := d.procedure | return d
  let types := env.shadow p.name
  let body := d.body.map (types.coreRow types.call)
  return {d with body}

def mapField (ty : String → String) : Source.Field → Source.Field
  | .slot f => .slot {f with type := f.type.map ty}
  | other => other

/-- Entry slots have parsed types. Exit fields still contain the place names. -/
@[inline] def mapFrame (frame : Source.Signature) (ty slot : String → String)
    (resolved : Option (Std.HashSet String) := none) :=
  let field := match resolved with
    | none => mapField ty
    | some names => fun f => match f with
      | .slot x => if names.contains x.name then f else mapField ty f
      | _ => f
  let entry := frame.entry.map field
  let exit := fun (edge : Source.Exit) => {edge with fields := edge.fields.map slot}
  {frame with entry, ok := exit frame.ok, err := exit frame.err}

def signature (env : TypeNames) (frame : Source.Signature) :=
  mapFrame frame env.slotType env.procedureSlot

private def dataTypes (ty call : String → String) (kind : String) (tail : List String) : List String :=
  match kind, tail with
  | "type","packed" :: _ | "bytefields",_ => tail
  | "type",["=",rhs] => ["=",ty rhs]
  | "record",["dynamic",spec] => ["dynamic",call spec]
  | _,fields =>
    let rest := (Source.recordOptions fields).2
    match rest with
    | "anchored" :: root :: slots =>
      fields.take (fields.length - rest.length) ++ "anchored" :: ty root :: slots.map (mapSlot ty)
    | _ => fields.map (mapSlot ty)

/-- Read types in a Surface data declaration before collecting its nominal names. -/
def dataNotation (words : List String) : List String := Id.run do
  unless words.any hasNotation do return words
  let (_,_,kind :: _ :: tail) := Source.recordModifiers words | return words
  unless dataKinds.contains kind do return words
  return words.take (words.length - tail.length) ++ dataTypes expandNotation expandNotation kind tail

/-- Resolve types before publishing a frame. Imported callers and the
    implementation then specialize exactly the same nominal constructors. -/
def declaration (env : TypeNames) (d : Source.Declaration)
    (resolved : Option (Std.HashSet String) := none) (scope := env.shadow) :
    Source.Declaration := Id.run do
  if env.isEmpty then return d
  if let some p := d.procedure then
    let types := scope p.name
    let frame := mapFrame p.frame types.slotType types.procedureSlot resolved
    return {d with procedure := some {p with frame}}
  let words := d.header.words
  if let some name := declared? d then
    let (_,_,kind :: raw :: tail) := Source.recordModifiers words | return d
    let types := scope raw
    let key := if kind == "bytefields" then env.getD name name
      else if kind == "type" && tail.head? == some "packed" && (Core.PackedFormat.scalar? name).isSome then name
      else (env.nominal? name).getD name
    let newName := Source.Targets.withName raw name key
    let sourceName? := if key == name then d.sourceName? else some (d.sourceName?.getD name)
    let rest := dataTypes types.resolve types.call kind tail
    let header := words.take (words.length-tail.length-1) ++ newName :: rest
    return {d with header := {d.header with content := .text header},sourceName?}
  if let "impl" :: name :: receiver :: params := words then
    let env := params.foldl (fun types n => types.erase n) env
    return {d with header := {d.header with content := .text (["impl",env.call name,env.resolve receiver] ++ params)}}
  if let ["bind",target,impl] := words then
    return {d with header := {d.header with content := ["bind",env.call target,env.call impl]}}
  return d

end TypeNames

end Vive.Surface.Frame
