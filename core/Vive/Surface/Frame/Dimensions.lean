-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax
import Vive.Surface.Frame.Codes
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.TypeNames
import Vive.Surface.IntegerConstant

/-! Array dimensions use the ordinary expression parser and exact integer
    arithmetic. Resolve only the families an array expression mentions. -/
namespace Vive.Surface.Frame.Dimension

def key (ts : Array Token) : String :=
  TypeNames.dimensionKey (String.join (ts.toList.map (·.text)))

/-- A count follows a comma in an explicit array or opens a trailing
    dimension. Counts contain no nested type arguments or indexes. -/
def stop? (ts : Array Token) (start : Nat) (suffix := false) : Option Nat := Id.run do
  for i in [start:ts.size] do
    let token := ts[i]!.text
    if (if suffix then token == "]" else token == ">" || token == ">>") then
      if i == start || (i == start+1 && ts[start]!.text.front.isDigit) then return none
      -- A malformed spelling like `1 2+3` must not reuse the binding for `12+3`.
      return if (Parser.splitNumber? ts start i).isNone then some i else none
    if [",", "<", "[", "]", ">", ">>"].contains token then return none
  return none

/-- Each pair brackets one symbolic count, excluding the closing bracket. -/
def uses (ts : Array Token) (suffixEnd := ts.size) : Array (Nat × Nat) := Id.run do
  let mut arrays := []
  let mut uses := #[]
  for i in [:ts.size] do
    match ts[i]!.text with
    | "<" => arrays := (ts[i-1]!.text == "array") :: arrays
    | ">" => arrays := arrays.drop 1
    | ">>" => arrays := arrays.drop 2
    | "," | "[" =>
      let suffix := ts[i]!.text == "["
      if (if suffix then i >= suffixEnd else arrays.head? != some true) then continue
      if let some stop := stop? ts (i+1) suffix then
        uses := uses.push (i+1,stop)
    | _ => pure ()
  return uses

private def family? (ts : Array Token) (i : Nat) : Option String := do
  if let some ref := Codes.codeAt? ts[i]!.text ts i then return ref.family
  guard (ts[i+1]?.any (·.text == "."))
  let (path,_) ← (Pass.finish reference {path := "",tokens := ts,pos := i}).toOption
  guard (path.text.endsWith ".len")
  return path.text.dropRight 4

def families (ts : Array Token) (names : Std.HashSet String) (resolve : String → String := id) : Std.HashSet String := Id.run do
  let mut names := names
  for i in [:ts.size] do
    if let some n := family? ts i then names := names.insert (resolve n)
  return names

def fold (length? : Token → Option Nat) : Expr → Option Int
  | .literal _ n => some n
  | .field base f => do
    guard (f.text == "len")
    return ← length? (← catalogName? base)
  | .binary op lhs rhs => do
    guard (["+", "-", "*", "/", "%"].contains op.text)
    (IntegerConstant.evaluate "" op (← fold length? lhs) (← fold length? rhs) false).toOption
  | _ => none

def length? (codes : Codes) (t : Token) :=
  (codes.groupAt? t).map (·.members.size)

private def evaluate (codes : Codes) (ts : Array Token) : Option (Array Token × String) := do
  let expanded ← (codes.resolve "" ts).toOption
  let run : Parse Expr := do let e ← expression; expect "<eof>"; return e
  let (e,_) ← (Pass.finish run {path := "",tokens := expanded.push {ts.back! with text := "<eof>"}}).toOption
  let n ← fold (length? codes) e
  return (expanded,toString n)

private def location (ts : Array Token) := (ts[0]!.sourceLine,ts[0]!.sourceColumn)

/-- A spelling can be shared if every family selects the same declaration
    in its template and in the client. A missing selection cannot inherit one. -/
def bind (codes : Codes) (types : TypeNames) (ts : Array Token) (caller : Source.Symbols := {}) : TypeNames := Id.run do
  for h : i in [:ts.size] do
    let some scope := codes.definition? ts[i].toSite | continue
    let some name := family? ts i | continue
    if scope.codes[name]? == caller[name]? then continue
    let value := (evaluate codes ts).map Prod.snd
    return {types with counts := types.counts.insert (location ts) value}
  let name := key ts
  if types.bindings.contains name then return types
  let some (expanded,literal) := evaluate codes ts | return types
  return (types.insert name literal).insert (key expanded) literal

def bound? (env : TypeNames) (ts : Array Token) :=
  match env.counts[location ts]? with
  | some value => value
  | none => env.bindings[key ts]?

/-- Leave the closing bracket and the first count token's position intact. -/
@[specialize] def substitute [Monad m] (ts : Array Token) (suffixEnd : Nat)
    (read : Array Token → m (Option String)) : m (Array Token) := do
  let mut out := #[]
  let mut start := 0
  for (i,stop) in uses ts suffixEnd do
    let some value ← read (ts.extract i stop) | continue
    out := (out ++ ts.extract start i).push {ts[i]! with text := value}
    start := stop
  return if start == 0 then ts else out ++ ts.extract start ts.size

private def withCounts (name? : Site → String → Option String) (read : Array Token → Except Token (Option String)) : TypeLookup :=
  {name?, counts := fun ts => do
    unless ts.any (fun t => t.text == "[" || t.text == "array") do return ts
    return (← substitute ts.toArray ts.length read).toList}

def lookup (env : TypeNames) (name? : Site → String → Option String) : TypeLookup :=
  if env.isEmpty then {name?} else withCounts name? fun count =>
    match env.counts[location count]? with
    | some none => throw count[0]!
    | some value => pure value
    | none => pure env.bindings[key count]?

/-- Resolve before a stored role loses its token sites. A missing catalog
    cannot then acquire a count from the importing file. -/
def declared (codes : Codes) (name? : Site → String → Option String) : TypeLookup :=
  withCounts name? fun count =>
    match evaluate codes count with
    | some (_,value) => pure (some value)
    | none => throw count[0]!

/-- Braced nominal declarations can fold arithmetic on integer literals
    before the file's names have been published. -/
def constants (ts : Array Token) : TypeNames :=
  (uses ts).foldl (fun env (first,last) => bind {} env (ts.extract first last)) {}

end Vive.Surface.Frame.Dimension
