-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Surface.Types
import Vive.Surface.Operations.Diagnostics
import Vive.Surface.Provider.Errors

namespace Vive.Surface.Driver
open Lean

abbrev Object := List (String × Json)

def json (fields : Object) : Json := Json.mkObj fields

def field? (obj : Json) (name : String) := (obj.getObjVal? name).toOption

def string? (obj : Json) (name : String) := (field? obj name).bind (·.getStr?.toOption)

def stringField (obj : Json) (name : String) : IO String := IO.ofExcept (obj.getObjValAs? String name)

private def safeInteger : Int := 2^53-1

/-- Surface uses decimal strings for values outside the JSON safe integer range. -/
def integerJson (number : Int) : Json :=
  if -safeInteger ≤ number && number ≤ safeInteger then toJson number else .str (toString number)

private def inputError (path : String) (site : Site) (message : String) : Except String α :=
  failAt path site "S_INPUT" message

private def inputInteger? (v : Json) : Option Int := do
  if let .str text := v then
    let x ← text.toInt?
    guard (toString x == text && (x < -safeInteger || safeInteger < x) &&
      -(2^63 : Int) ≤ x && x < 2^64)
    return x
  let .num n := v | none
  guard (n.exponent == 0)
  let x := n.mantissa
  guard (-safeInteger ≤ x && x ≤ safeInteger)
  return x

def boundWords (types : TypeEnv) (fn : CheckedFunction) (args : Array Json) : Except String (Array UInt64) := do
  let s := fn.decl.name.toSite
  if args.size != fn.params.size then
    inputError fn.path s s!"entry needs {fn.params.size} input values"
  let mut values : Array UInt64 := #[]
  for ((_,ty),v) in fn.params.zip args do
    if ty == .named "Bool" then
      let .bool b := v | inputError fn.path s "Bool input requires JSON true or false"
      values := values.push (if b then 1 else 0)
    else if let some domain := types.domain ty then
      let some x := inputInteger? v | inputError fn.path s "JSON inputs require safe integer numbers, Bool, or canonical large decimal strings"
      let signed := domain.lower < 0
      let lo : Int := if signed then -(2^63) else 0
      let hi : Int := if signed then 2^63-1 else 2^64-1
      unless lo ≤ x && x ≤ hi do inputError fn.path s "input is outside its numeric word carrier"
      values := values.push (x % (2^64 : Int)).toNat.toUInt64
    else
      failAt fn.path s "S_UNSUPPORTED" "standalone execution requires a scalar entry; use emit-core-export for a structured boundary"
  unless types.isScalar fn.result do
    failAt fn.path s "S_UNSUPPORTED" "standalone execution requires a scalar result; use emit-core-export for a structured boundary"
  return values

def observed (types : TypeEnv) (result : Ty) (raw : Json) : Except String Json := do
  match ← raw.getObjValAs? String "status" with
  | "err" => return json [("status","trap")]
  | "ok" =>
    let rows ← (← raw.getObjVal? "rows").getArr?
    let values := rows.filterMap fun row => (row.getObjValAs? Nat "word").toOption
    let #[word] := values | throw "unexpected Core result shape"
    let value ← if result == .named "Bool" then do
      if word > 1 then throw "invalid Bool result from Core"
      pure (toJson (word == 1))
    else
      let signed := (types.domain result).any (·.lower < 0)
      pure (integerJson (if signed && 2^63 ≤ word then (word : Int) - 2^64 else word))
    return json [("status","ok"),("value",value)]
  | _ => throw "unexpected Core result status"

/-- Lower-level diagnostics retain the source location in their text across Core admission.
    The CLI presents the structured Surface record on the JSON wire. -/
def diagnostic? (message : String) : Option Json := do
  let (message,details) := Operations.Diagnostics.separateDetails message
  let parts := message.splitOn ": "
  let pair := parts.zipIdx.find? fun (s,_) => s.startsWith "S_"
  let (code,i) ← pair
  let location := String.intercalate ": " (parts.take i)
  let pieces := (location.splitOn ":").reverse
  let col :: line :: path := pieces | none
  let line ← line.toNat?
  let col ← col.toNat?
  let file := String.intercalate ":" path.reverse
  let fields := [("code",toJson code),("line",toJson line),("column",toJson col),
    ("message",toJson (String.intercalate ": " (parts.drop (i+1))))]
  return json (fields ++ (details.toList.map fun d => ("details",d)) ++ (if file.isEmpty || file == "<source>" then [] else [("source",toJson file)]))

def toolError (message : String) : Json := json [("status","tool-error"),("message",message)]

def failure (e : IO.Error) : UInt32 × Json :=
  if let some d := Provider.rejection? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else if let some d := diagnostic? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else (3,toolError e.toString)

end Vive.Surface.Driver
