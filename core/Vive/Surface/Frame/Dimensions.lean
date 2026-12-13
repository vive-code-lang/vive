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

def families (ts : Array Token) (names : Std.HashSet String) (resolve : String → String := id) : Std.HashSet String := Id.run do
  let mut names := names
  for h : i in [:ts.size] do
    let name := ts[i].text
    if let some ref := Codes.codeAt? name ts i then
      names := names.insert (resolve ref.family)
    else if ts[i+1]?.any (·.text == ".") then
      if let .ok (path,_) := Pass.finish reference {path := "",tokens := ts,pos := i} then
        if path.text.endsWith ".len" then names := names.insert (resolve (path.text.dropRight 4))
  return names

def fold (length? : String → Option Nat) : Expr → Option Int
  | .literal _ n => some n
  | .field base f => do
    guard (f.text == "len")
    return ← length? (← catalogName? base).text
  | .binary op lhs rhs => do
    guard (["+", "-", "*", "/", "%"].contains op.text)
    (IntegerConstant.evaluate "" op (← fold length? lhs) (← fold length? rhs) false).toOption
  | _ => none

/-- Keep the source spelling and its qualified-member expansion. Headers
    use the former. Expression bodies can arrive with ordinals resolved. -/
def bind (codes : Codes) (types : TypeNames) (ts : Array Token) : TypeNames := Id.run do
  let name := key ts
  if types.bindings.contains name then return types
  let .ok expanded := codes.resolve "" ts | return types
  let run : Parse Expr := do let e ← expression; expect "<eof>"; return e
  let .ok (e,_) := Pass.finish run {path := "",tokens := expanded.push {ts.back! with text := "<eof>"}} | return types
  let some n := fold (fun name => (codes.group? name).map (·.members.size)) e | return types
  let literal := toString n
  return (types.insert name literal).insert (key expanded) literal

/-- Braced nominal declarations can fold arithmetic on integer literals
    before the file's names have been published. -/
def constants (ts : Array Token) : TypeNames :=
  (uses ts).foldl (fun env (first,last) => bind {} env (ts.extract first last)) {}

end Vive.Surface.Frame.Dimension
