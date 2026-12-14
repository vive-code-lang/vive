-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Core.IR.TypeBound
import Vive.SourceSlots.Names

namespace Vive.Core

inductive TypeExpr where
  | array (count : Nat) (elem : TypeExpr)
  | integer (d : IntDomain)
  | app (name : String) (args : List TypeExpr)
  deriving Inhabited

namespace TypeExpr

@[inline] def plain (c : Char) := c != ',' && c != '<' && c != '>'

private theorem skip_ge (s : String) (stop i : String.Pos) :
    i.byteIdx ≤ (Substring.takeWhileAux s stop plain i).byteIdx := by
  fun_induction Substring.takeWhileAux s stop plain i <;> rw [Substring.takeWhileAux.eq_1] <;>
    simp_all [-Nat.not_lt] <;> omega

/-- Skip plain text up to an angle bracket or comma. These delimiters each
    occupy one byte. Only a comma at depth zero finishes an argument. -/
def arguments (source : String) (start : String.Pos := 0) (stop : String.Pos := source.endPos) :
    Result (List String) :=
  scan start start 0 []
where
  scan (first pos : String.Pos) (depth : Nat) (rev : List String) : Result (List String) :=
    let i := Substring.takeWhileAux source stop plain pos
    if inside : i.byteIdx < stop.byteIdx then
      let c := Text.scalarAt source i.byteIdx
      let j : String.Pos := ⟨i.byteIdx + 1⟩
      if c == '<' then scan first j (depth + 1) rev
      else if c == '>' then
        if depth == 0 then throw "unexpected '>' in type arguments"
        else scan first j (depth - 1) rev
      else if depth != 0 then scan first j depth rev
      else
        let part := (source.extract first i).trim
        if part.isEmpty then throw "expected a type argument before ','"
        else scan j j 0 (part :: rev)
    else do
      unless depth == 0 do throw "unterminated type argument"
      let part := (source.extract first i).trim
      if part.isEmpty then throw "expected a type argument"
      return rev.reverseAux [part]
  termination_by stop.byteIdx - pos.byteIdx
  decreasing_by all_goals
    have le := skip_ge source stop pos
    exact Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt le inside) (Nat.lt_succ_of_le le)

/-- The head ends just before the opening angle. Both delimiters occupy
    one byte, even when the argument spellings use non-ASCII characters. -/
def applicationArgs (source head : String) : Result (List String) := do
  unless source.back == '>' do throw s!"expected '>' in type '{source}'"
  arguments source ⟨head.utf8ByteSize + 1⟩ ⟨source.utf8ByteSize - 1⟩

end TypeExpr

/-- One scan validates the constructor and finds the argument boundary.
    The general reader also handles whitespace. -/
def typeApplication (source : String) : Result (String × List String) :=
  match SourceSlots.symbolEnd? source with
  | none => read source
  | some i =>
    if i == source.utf8ByteSize then .ok (source, [])
    else if Text.scalarAt source i == '<' && source.back == '>' then do
      return (source.extract 0 ⟨i⟩, ← TypeExpr.arguments source ⟨i+1⟩ ⟨source.utf8ByteSize - 1⟩)
    else read source
where
  read (source : String) : Result (String × List String) := do
    let s := source.trim
    let head := Text.before s '<'
    let name ← SourceSlots.declaration head.trim
    if head == s then return (name, [])
    return (name, ← TypeExpr.applicationArgs s head)

def TypeExpr.parse : Nat → String → Result TypeExpr
  | 0, _ => throw "invalid type expression"
  | fuel + 1, source => do
    let (name, args) ← typeApplication source
    if name == "array" then
      let [elem,size] := args | throw "expected array<type,count>"
      if size == "prefix" then return .app "array" [← TypeExpr.parse fuel elem]
      let some n := size.toNat? | throw "array length must be a positive integer"
      if n == 0 then throw "array length must be a positive integer"
      return .array n (← TypeExpr.parse fuel elem)
    if name == "range" && !args.isEmpty then return .integer (← IntDomain.parseRange args)
    return .app name (← args.mapM (TypeExpr.parse fuel))

def TypeExpr.read (s : String) := TypeExpr.parse (s.length + 1) s

def TypeExpr.render : TypeExpr → String
  | .array n elem => s!"array<{elem.render},{n}>"
  | .integer d => d.spelling
  | .app "array" [elem] => s!"array<{elem.render},prefix>"
  | .app n [] => n
  | .app n args => n ++ "<" ++ String.intercalate "," (args.map TypeExpr.render) ++ ">"

/-- Name and canonical argument spellings of a call, including nested types. -/
def nameArg (source : String) : Result (String × List String) := do
  if SourceSlots.symbol source || SourceSlots.columnName source then return (source, [])
  let .app name args ← TypeExpr.read source | throw "expected a procedure name"
  return (name, args.map TypeExpr.render)

/-- A packed layout in the byte-view constructor specifies its scalar
    encoding and order. It is resolved before nominal type arguments. -/
def TypeExpr.packed? (name : String) (args : List TypeExpr) : Option (Bool × PackedFormat) := do
  guard (name == "bytes" || name == "mutbytes")
  let [.app layout []] := args | none
  return (name == "mutbytes", ← PackedFormat.scalar? layout)

/-- The source name, type parameters and procedure-only bounds from a header. -/
structure ProcedureName where
  name : String
  params : List String
  bounds : List (TypeBound × String)

def ProcedureName.parameter (arg : String) : Result (String × String) := do
  let (param, bound) ← match (arg.splitOn ":").map String.trim with
    | [n] => pure (n, "")
    | [n,b] => do
      unless (TypeBound.ofName? b).isSome do
        throw s!"unknown bound '{b}'. Use key, ord, integer or float"
      pure (n,b)
    | _ => throw s!"expected a type parameter, got '{arg}'"
  let n ← SourceSlots.identifier param
  if reservedTypeName n then throw s!"reserved type name '{n}'"
  return (n, bound)

def declaredProc (source : String) : Result ProcedureName := do
  let (name, args) ← typeApplication source
  let binds ← args.mapM ProcedureName.parameter
  let params := binds.map Prod.fst
  Identifier.distinct "type parameter" params (fun n => s!"{name}.{n}")
  let bounds := binds.filterMap fun (n,b) => (TypeBound.ofName? b).map (·,n)
  return ⟨name, params, bounds⟩

def declaredName (source : String) : Result (String × List String) := do
  let d ← declaredProc source
  unless d.bounds.isEmpty do
    throw "type constraints belong in procedure declarations"
  return (d.name, d.params)

end Vive.Core
