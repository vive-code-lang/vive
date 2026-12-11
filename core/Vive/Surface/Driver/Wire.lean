-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.InputArity
import Vive.Core.Decimal
import Vive.Identifier.Qualified
import Lean.Data.Json
import Vive.Surface.Types
import Vive.Surface.Operations.Diagnostics
import Vive.Surface.CoreRejection

namespace Vive.Surface.Driver
open Lean

abbrev Object := List (String × Json)

def json (fields : Object) : Json := Json.mkObj fields

def field? (obj : Json) (name : String) := (obj.getObjVal? name).toOption

def string? (obj : Json) (name : String) := (field? obj name).bind (·.getStr?.toOption)

def stringField (obj : Json) (name : String) : IO String := IO.ofExcept (obj.getObjValAs? String name)

def typeJson : Ty → Json
  | .result ok err => json [("Result",.arr #[typeJson ok,typeJson err])]
  | .host n => json [("host",n)]
  | ty => toJson ty.spelling

private def safeInteger : Int := 2^53-1

/-- Surface uses decimal strings for values outside the JSON safe integer range. -/
def integerJson (number : Int) : Json :=
  if -safeInteger ≤ number && number ≤ safeInteger then toJson number else .str (toString number)

/-- Accept the same unquoted inputs as package calls, or one JSON array. -/
def inputArray (args : List String) : Except String (Array Json) := do
  let values : List Json ← args.mapIdxM fun i arg => do
    if let some n := Core.decimalInt? arg then return integerJson n
    if arg.startsWith "hex:" || arg.startsWith "span:" || arg.startsWith "bits:" then return .str arg
    let value ← (Json.parse arg).mapError fun reason =>
      s!"--inputs argument {i+1} must be a number, true, false, hex:bytes, span:words, bits:word or JSON ({reason})"
    -- JsonNumber's integer mantissa loses the sign of a decimal zero.
    if let .num n := value then
      if n.mantissa == 0 && arg.startsWith "-" then return .str arg
    return value
  match values with
  | [.arr xs] => return xs
  | _ => return values.toArray

/-- A missing argument list denotes a call with no inputs. -/
def requestInputs (r : Json) : Except String (Array Json) :=
  match field? r "inputs" with
  | none => .ok #[]
  | some (.arr values) => .ok values
  | some _ => .error "inputs must be a JSON array"

def inputError (path : String) (site : Site) (message : String) : Except String α :=
  failAt path site "S_INPUT" message

def inputResult (path : String) (site : Site) : Except String α → Except String α
  | .ok value => .ok value
  | .error reason => inputError path site reason

def wrongInputCount (fn : CheckedFunction) (given : Nat) : Except String α :=
  inputError fn.path fn.decl.name.toSite (inputArityError fn.decl.name.text (fn.params.toList.map Prod.fst) given)

/-- Decode a canonical integer before choosing the carrier from the declared type. -/
def inputInteger? (v : Json) : Option Int := do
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

/-- Bind one JSON argument to its Core transport word. The procedure checks
    its declared interval after binding. -/
def bindWord (types : TypeEnv) (path : String) (s : Site) (name : String) (ty : Ty) (v : Json) : Except String UInt64 := do
  if ty == .named "Bool" then
    let .bool b := v | inputError path s s!"{name} expects true or false"
    return if b then 1 else 0
  else if let some domain := types.domain ty then
    let some x := inputInteger? v |
      inputError path s s!"{name} expects an integer. In JSON, quote only decimal integers whose magnitude exceeds {safeInteger}."
    let signed := domain.lower < 0
    let lo : Int := if signed then -(2^63) else 0
    let hi : Int := if signed then 2^63-1 else 2^64-1
    unless lo ≤ x && x ≤ hi do inputError path s s!"{name} requires an integer in {lo}..{hi}"
    return (x % (2^64 : Int)).toNat.toUInt64
  else
    failAt path s "S_UNSUPPORTED" "standalone execution requires a scalar entry; use emit-core-export for a structured boundary"

def boundWords (types : TypeEnv) (fn : CheckedFunction) (args : Array Json) : Except String (Array UInt64) := do
  let s := fn.decl.name.toSite
  if args.size != fn.params.size then wrongInputCount fn args.size
  let values ← (fn.params.zip args).mapM fun ((name,ty),v) => bindWord types fn.path s name ty v
  unless types.isScalar fn.result do
    failAt fn.path s "S_UNSUPPORTED" "standalone execution requires a scalar result; use emit-core-export for a structured boundary"
  return values

/-- Decode the single returned Core word using the declared Surface result type. -/
def observeWord (types : TypeEnv) (result : Ty) (word : Nat) : Except String Json := do
  if result == .named "Bool" then
    if word > 1 then throw "invalid Bool result from Core"
    return toJson (word == 1)
  let signed := (types.domain result).any (·.lower < 0)
  return integerJson (if signed && 2^63 ≤ word then (word : Int) - 2^64 else word)

def observeScalar (types : TypeEnv) (result : Ty) (ok : Bool) (words : List Nat) : Except String Json := do
  unless ok do return json [("status","trap")]
  let [word] := words | throw "unexpected Core result shape"
  let value ← observeWord types result word
  return json [("status","ok"),("value",value)]

/-- A file name can start with S_ or contain separators. A diagnostic code
    follows a complete token location and occupies a field of its own. -/
def diagnostic? (message : String) : Option Json :=
  let (message,details) := Operations.Diagnostics.separateDetails message
  let parts := message.splitOn ": "
  parts.zipIdx.findSome? fun (code,i) => do
    guard (code.startsWith "S_" && Identifier.valid code)
    let location := String.intercalate ": " (parts.take i)
    let (row,col) ← splitAtLast? location ':'
    let (file,line) := (splitAtLast? row ':').getD ("",row)
    let line ← line.toNat?
    let col ← col.toNat?
    let fields := [("code",toJson code),("line",toJson line),("column",toJson col),
      ("message",toJson (String.intercalate ": " (parts.drop (i+1))))]
    return json (fields ++ (details.toList.map fun d => ("details",d)) ++ (if file.isEmpty || file == "<source>" then [] else [("source",toJson file)]))

def toolError (message : String) : Json := json [("status","tool-error"),("message",message)]

def failure (e : IO.Error) : UInt32 × Json :=
  if let some d := CoreRejection.read? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else if let some d := diagnostic? e.toString then (2,json [("status","rejected"),("diagnostic",d)])
  else (3,toolError e.toString)

end Vive.Surface.Driver
