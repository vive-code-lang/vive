-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Source.Syntax
import Vive.Source.Targets
import Vive.Source.LayoutQuery

namespace Vive.Surface.Frame

/-- Nominal bindings exported by a module. -/
abbrev TypeBindings := Std.HashMap String String

/-- A file can also select a nominal by prefix. The index is shared with
    other files and is only queried for the short name being read. -/
structure TypeNames where
  bindings : TypeBindings := {}
  prefixes : List String := []
  provider? : String → Option String := fun _ => none
  deriving Inhabited

instance : Coe TypeBindings TypeNames := ⟨fun bindings => {bindings}⟩

namespace TypeNames

def isEmpty (s : TypeNames) := s.bindings.isEmpty && s.prefixes.isEmpty

def insert (s : TypeNames) (name target : String) := {s with bindings := s.bindings.insert name target}

def insertMany (s own : TypeNames) : TypeNames :=
  let scope := if own.prefixes.isEmpty then s else own
  {scope with bindings := s.bindings.insertMany own.bindings}

def intrinsic (name : String) : Bool :=
  match Core.parseTy [] name with
  | .ok (.named ..) => name == "Word"
  | _ => true

/-- An explicit alias wins. Keep both providers of an ambiguous
    suffix so users can resolve it without searching their imports. -/
def selection (s : TypeNames) (name : String) : Except (String × String) (Option String) := Id.run do
  if let some target := s.bindings[name]? then return .ok (some target)
  if s.prefixes.isEmpty || name.isEmpty || name.contains '.' || name.contains ':' then return .ok none
  let mut selected := none
  for stem in s.prefixes do
    if let some target := s.provider? (stem ++ name) then
      if let some first := selected then
        if first != target then return .error (first,target)
      selected := some target
  if selected.isSome && ((s.provider? name).isSome || intrinsic name) then return .ok none
  return .ok selected

def lookup? (s : TypeNames) (name : String) : Option String :=
  (s.selection name).toOption.join

def ambiguity? (s : TypeNames) (name : String) : Option String := do
  let .error (first,second) := s.selection name | none
  guard ((s.provider? name).isNone && !intrinsic name)
  return s!"ambiguous short name '{name}' matches '{first}' and '{second}'. Write the full name"

/-- A selected suffix depends on the whole family choice. A call
    whose lookup missed may also change meaning if a type is added. -/
def queries (s : TypeNames) (name : String) (seen : Std.HashSet String) (call := false) : Std.HashSet String := Id.run do
  if s.prefixes.isEmpty || s.bindings.contains name then return seen
  let selected := (s.lookup? name).isSome
  unless selected || (call && !intrinsic name && (s.provider? name).isNone) do return seen
  let seen := if selected then seen.insert name else seen
  return s.prefixes.foldl (fun acc stem => acc.insert (stem ++ name)) seen

private def changed (s : TypeNames) (before after_ : Source.Line)
    (seen : Std.HashSet String) : Std.HashSet String := Id.run do
  let mut seen := seen
  for old in before.words, new in after_.words do
    if old != new then
      for name in old.split (fun c => !c.isAlphanum && c != '_') do
        seen := s.queries name seen
  return seen

/-- Every use in a physical declaration occurs in a word changed by
    nominal substitution. Preserve those queries with the declaration. -/
private def tracked (s : TypeNames) (d result : Source.Declaration) (body := false) : Source.Declaration :=
  let queries := Id.run do
    if s.prefixes.isEmpty then return d.missingTypes?
    let mut seen := s.changed d.header result.header (.ofList (d.missingTypes?.getD []))
    if body then
      for old in d.body, new in result.body do seen := s.changed old new seen
    return if seen.isEmpty then none else some seen.toList
  {result with missingTypes? := queries}

def getD (s : TypeNames) (name fallback : String) := (s.lookup? name).getD fallback

def hasNotation (ty : String) := ty.contains '&' || ty.contains '['

/-- A prefix loan borrows the complete following type. A trailing dimension
    wraps the type before it, including any earlier dimensions. -/
private def explicitType : Nat → String → String
  | 0, ty => ty
  | fuel+1, ty => Id.run do
    if !hasNotation ty then return ty
    if ty.startsWith "&" then return "ref<" ++ explicitType fuel (ty.drop 1) ++ ">"
    if ty.endsWith "]" then
      let openType := ty.toSubstring.dropRight 1
      let width := (openType.takeRightWhile (· != '[')).toString
      let item := explicitType fuel (openType.dropRight (width.length+1)).toString
      if width.isEmpty then return "slice<" ++ item ++ ">"
      return "array<" ++ item ++ "," ++ width ++ ">"
    let head := ty.takeWhile (· != '<')
    if head == ty || !ty.endsWith ">" then return ty
    let .ok args := Core.TypeExpr.arguments ((ty.drop (head.length + 1)).dropRight 1) | return ty
    return head ++ "<" ++ String.intercalate "," (args.map (explicitType fuel)) ++ ">"

/-- A result origin belongs to the outermost loan. -/
def expandNotation (ty : String) : String := Id.run do
  if !hasNotation ty then return ty
  let value := ty.takeWhile (· != '@')
  return explicitType value.length value ++ ty.drop value.length

def declared? (d : Source.Declaration) : Option String := do
  let (_,_,kind :: name :: _) := Source.recordModifiers d.header.words | none
  guard (["type","record","variant","resource","host"].contains kind)
  return Source.Targets.name name

def erase (s : TypeNames) (name : String) : TypeNames :=
  if s.prefixes.isEmpty then {s with bindings := s.bindings.erase name}
  else s.insert name name

def shadow (env : TypeNames) (name : String) : TypeNames := Id.run do
  if env.isEmpty || !name.contains '<' then return env
  let .ok fn := Core.declaredProc name | return env
  return fn.params.foldl (fun e n => e.erase n) env

/-- Keep a length in the array argument namespace, separate from type paths. -/
def dimensionKey (expression : String) := "array," ++ expression

/-- Substitute constructors, leaving place names after @ untouched. The
    underlying type parser still checks applications in the resolved scope. -/
def resolve (env : TypeNames) (ty : String) : String := Id.run do
  if env.isEmpty then return ty
  let mut first : String.Pos := 0
  let mut pos : String.Pos := 0
  let qualified := ty.contains ':' || ty.contains '.' || ty.contains ','
  let mut arrays := []
  let mut result := ""
  while !ty.atEnd pos do
    let c := ty.get pos
    if c == '@' then break
    if c == '<' || c == '>' || c == ',' then
      let n := ty.extract first pos
      let name := n.trim
      let length := c == '>' && arrays.head? == some true
      let value := if length then env.getD (dimensionKey name) n
        else if !qualified || !name.contains ':' then env.getD name n else n
      if qualified then
        if c == '<' then arrays := (name == "array") :: arrays
        if c == '>' then arrays := arrays.drop 1
      result := (result ++ value).push c
      first := ty.next pos
    pos := ty.next pos
  let n := ty.extract first pos
  return result ++ env.getD n.trim n ++ ty.extract pos ty.endPos

def annotation (env : TypeNames) (ty : String) :=
  env.resolve (expandNotation ty)

def call (env : TypeNames) (target : String) : String :=
  if (env.isEmpty && !hasNotation target) || !target.contains '<' then target else
  let name := Source.Targets.name target
  name ++ env.annotation (target.drop name.length)

/-- Substitute a slot's type annotation. A protocol marker carries its
    state in the same position after the colon. -/
def mapSlot (typeName : String → String) (token : String) : String :=
  if token.startsWith "@" then token else
  match token.splitOn ":" with
  | [key,ty] => key ++ ":" ++ typeName ty
  | key :: ty :: rest => key ++ ":" ++ typeName (String.intercalate ":" (ty :: rest))
  | _ => token

def slot (env : TypeNames) := mapSlot env.resolve

/-- In a procedure header, the exact annotation `vacant` specifies
    occupancy. Nested types and record fields use the nominal scope. -/
def procedureSlot (env : TypeNames) := mapSlot (fun ty => if ty == "vacant" then ty else env.resolve ty)

/-- Type operands are resolved before any local value names. -/
def layoutOperands (env : TypeNames) : List String → List String
  | out :: ty :: edge => out :: env.resolve ty :: edge
  | args => args

/-- Local declarations, layout queries and call targets can name types. -/
def coreBody (env : TypeNames) (d : Source.Declaration) : Source.Declaration := Id.run do
  if env.isEmpty then return d
  let some p := d.procedure | return d
  let types := env.shadow p.name
  let body := d.body.map fun l =>
    let words := match l.words with
      | "locals" :: xs => "locals" :: xs.map types.slot
      | words => Id.run do
        let (label,line) := Source.statement words
        if let op :: args := line then
          if (Source.LayoutQuery.fromOp? op).isSome then
            return (label.map (· ++ ":")).toList ++ op :: types.layoutOperands args
        Source.Targets.mapApplications words (pure ∘ types.call)
    {l with content := .text words}
  return types.tracked d {d with body} true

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
  mapFrame frame env.resolve env.procedureSlot

private def dataTypes (ty call : String → String) (kind : String) (tail : List String) : List String :=
  match kind, tail with
  | "host",fields => fields.map (mapSlot fun t => if t.startsWith "slice." then "slice." ++ ty (t.drop 6) else ty t)
  | "type","packed" :: _ => tail
  | "type",["=",rhs] => ["=",ty rhs]
  | "record",["dynamic",spec] => ["dynamic",call spec]
  | _,"anchored" :: root :: fields => "anchored" :: ty root :: fields.map (mapSlot ty)
  | _,fields => fields.map (mapSlot ty)

/-- Read types in a Surface data declaration before collecting its nominal names. -/
def dataNotation (words : List String) : List String := Id.run do
  unless words.any hasNotation do return words
  let (_,_,kind :: _ :: tail) := Source.recordModifiers words | return words
  if !["record","variant","type","resource"].contains kind then return words
  return words.take (words.length - tail.length) ++ dataTypes expandNotation expandNotation kind tail

/-- Resolve types before publishing a frame. Imported callers and the
    implementation then specialize exactly the same nominal constructors. -/
def declaration (env : TypeNames) (d : Source.Declaration)
    (resolved : Option (Std.HashSet String) := none) : Source.Declaration := Id.run do
  if env.isEmpty then return d
  let words := d.header.words
  if let some p := d.procedure then
    let types := env.shadow p.name
    let (before,after) := words.span (· != "in")
    let slot := match resolved with
      | none => types.procedureSlot
      | some names => fun w => if names.contains (w.takeWhile (· != ':')) then w else types.procedureSlot w
    let header := {d.header with content := .text (before ++ after.map slot)}
    let frame := mapFrame p.frame types.resolve types.procedureSlot resolved
    return types.tracked d {d with header,procedure := some {p with frame}}
  if let some name := declared? d then
    let (_,_,kind :: raw :: tail) := Source.recordModifiers words | return d
    let types := env.shadow raw
    let newName := env.getD name name ++ raw.drop name.length
    let rest := dataTypes types.resolve types.call kind tail
    let header := words.take (words.length-tail.length-1) ++ newName :: rest
    return types.tracked d {d with header := {d.header with content := .text header}}
  if let "impl" :: name :: receiver :: params := words then
    let env := params.foldl (fun types n => types.erase n) env
    let body := d.body.map fun l => match l.words with
      | ["type",n,t] => {l with content := ["type",n,env.resolve t]}
      | _ => l
    return env.tracked d {d with header := {d.header with content := .text (["impl",name,env.resolve receiver] ++ params)},body} true
  if let ["dynamic",name,receiver] := words then
    let body := d.body.map fun l => match l.words with
      | [tag,t] => {l with content := [tag,env.resolve t]}
      | _ => l
    return env.tracked d {d with header := {d.header with content := ["dynamic",env.call name,env.resolve receiver]},body} true
  if let ["bind",target,impl] := words then
    return env.tracked d {d with header := {d.header with content := ["bind",env.call target,env.call impl]}}
  return d

end TypeNames
end Vive.Surface.Frame
