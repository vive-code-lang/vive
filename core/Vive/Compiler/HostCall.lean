-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.InputArity
import Vive.Core.Check
import Vive.Core.HostEntry.Carrier
import Vive.Core.Reference.Host
import Vive.Core.WordLiteral
import Vive.Surface.Lexer.Decimal

namespace Vive.Compiler
open Core Lean

namespace HostCall

def decodeWord (word : String) : Result UInt64 := do
  let some n := word.toNat? | throw s!"expected an unsigned decimal word, got '{word}'"
  unless n < 2 ^ 64 do throw s!"word out of range: '{word}'"
  return n.toUInt64

private def decodeInt (t : Ty) (d : IntDomain) (text : String) : Result UInt64 := do
  if t == .word then return ← decodeWord text
  let some n := decimalInt? text | throw s!"expected a decimal {t.spelling}, got '{text}'"
  unless d.contains n do throw s!"'{text}' is outside {t.spelling}"
  return intWord n

private def decodeFloat (p : IEEE.Precision) (text : String) : Result (IEEE.Raw p) := do
  if text.startsWith "bits:" then
    let some raw ← wordLiteral? (text.drop 5) | throw "expected an unsigned word after bits:"
    unless raw.toNat < 2^p.width do throw s!"bits outside {p.spelling}"
    return BitVec.ofNat p.width raw.toNat
  let some raw := Surface.decimalBits? p text
    | throw s!"expected a decimal {p.spelling} or bits:WORD, got '{text}'"
  return raw

private def nibble (c : Char) : Result Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
  throw "expected a hexadecimal byte"

def decodeHex (text : String) : Result ByteArray := do
  let mut result := ByteArray.emptyWithCapacity (text.utf8ByteSize / 2)
  let mut pos := text.mkIterator
  while pos.hasNext do
    let low := pos.next
    unless low.hasNext do throw "hex input needs two digits per byte"
    result := result.push (((← nibble pos.curr)*16 + (← nibble low.curr)).toUInt8)
    pos := low.next
  return result

private def span (text : String) : Result (Array UInt64) := do
  if text.isEmpty then return #[]
  let mut words := #[]
  let mut start := 0
  repeat
    let stop := text.nextUntil (· == ',') start
    words := words.push (← decodeWord (text.extract start stop))
    if text.atEnd stop then break
    start := text.next stop
  return words

/-- The values shared by Reference and a generated C probe. -/
inductive Value where
  | word (rep : IntRep) (n : UInt64)
  | boolean (b : Bool)
  | bytes (data : ByteArray) (writable : Bool)
  | span (data : Array UInt64)
  | fp (p : IEEE.Precision) (bits : IEEE.Raw p)

structure Argument where
  name : String
  value : Value

def Argument.input (a : Argument) : HostInput :=
  match a.value with
  | .word _ n => .word n
  | .boolean b => .boolean b
  | .fp p bits => .fp p bits
  | .bytes data writable => if writable then .mutbytes data else .bytes data
  | .span data => .span data.toSubarray

def Argument.word? (a : Argument) : Option UInt64 :=
  match a.value with
  | .word _ n => some n
  | _ => none

def Argument.byteRegion (a : Argument) : Option Bool :=
  match a.value with
  | .bytes _ writable => some writable
  | _ => none

def Argument.prepare (s : Slot) (text : String) : Result Argument := do
  if let some d := s.ty.intDomain? then
    let n ← decodeInt s.ty d text
    return ⟨s.name,.word d.rep n⟩
  match s.ty with
  | .fp p => return ⟨s.name,.fp p (← decodeFloat p text)⟩
  | .boolean =>
    match text with
    | "true" => return ⟨s.name,.boolean true⟩
    | "false" => return ⟨s.name,.boolean false⟩
    | _ => throw s!"{s.name} expects true or false"
  | .bytes | .mutbytes | .packedBytes .. =>
    unless text.startsWith "hex:" do throw s!"{s.name} expects hex: followed by byte pairs"
    let data ← decodeHex (text.drop 4)
    return ⟨s.name,.bytes data s.ty.isExclusiveView⟩
  | .span =>
    unless text.startsWith "span:" do throw s!"{s.name} expects span: followed by comma-separated words"
    return ⟨s.name,.span (← span (text.drop 5))⟩
  | _ => throw s!"{s.name}: use an external oracle for {s.ty.spelling} inputs"

end HostCall

/-- Prepared inputs and ordered result slots for one checked entry. -/
structure HostCall where
  arguments : List HostCall.Argument
  outputs : Array (String × IntRep)

namespace HostCall

def results (d : Proc) : Result (Array (String × IntRep)) := do
  (← d.hostSuccessResults).toArray.mapM fun (s,_) => do
    let some rep := s.ty.hostResultRep? | throw "use an external oracle for this result ABI"
    return (s.name,rep)

/-- Like the external C wrapper, publish vacant slots only on success,
    including slots that an internal caller can also read on refusal. -/
def prepareWith (p : Checked) (root : String) (inputs : List α)
    (read : Slot → α → Result Argument) : Result HostCall := do
  let d := (← p.entry root).decl
  let outputs ← results d
  let live := d.args.filter (·.live)
  unless live.length == inputs.length do throw (inputArityError d.sourceName (live.map (·.name)) inputs.length)
  let args ← (live.zip inputs).mapM fun (s,value) => read s value
  return ⟨args,outputs⟩

def prepare (p : Checked) (root : String) (inputs : List String) : Result HostCall :=
  prepareWith p root inputs Argument.prepare

/-- The output pointers are observable on both exits. On refusal the caller
    expects to find the sentinel it wrote before the call. -/
structure Observation where
  ok : Bool
  words : Array Int
  regions : Array (Array Nat)

def sentinel : Int := 2^64 - 1

def Observation.status (o : Observation) : String :=
  if o.ok then "ok" else "err"

instance : ToJson Observation where
  toJson o := Id.run do
    if !o.ok && o.words.any (· != sentinel) then
      return Json.mkObj [("status",toJson "clobbered"),("outputs",toJson o.words)]
    let result := if !o.ok then Json.null else
      if o.words.size == 1 then toJson o.words[0]! else toJson o.words
    return Json.mkObj ([("status",toJson o.status),("result",result)] ++
      (if o.regions.isEmpty then [] else [("mutableBytes",toJson o.regions)]))

def integers (abi : HostCall) (ok : Bool) (values : Array UInt64) : Array Int :=
  values.mapIdx fun i raw =>
    let rep := abi.outputs[i]!.2
    let value := rep.decode raw
    if !ok && value == rep.decode 0xffffffffffffffff then sentinel else value

def mutableRegions (arguments : List Argument) (regions : Array ByteArray) : Array (Array Nat) :=
  ((arguments.filterMap (·.byteRegion)).zip regions.toList).filterMap (fun (writable,data) =>
    if writable then some (data.data.map UInt8.toNat) else none) |>.toArray

def initialRegions (arguments : List Argument) : Array (Array Nat) :=
  (arguments.filterMap fun a => match a.input with
    | .mutbytes data => some (data.data.map UInt8.toNat) | _ => none).toArray

def observe (abi : HostCall) (result : RunReport × Array ByteArray) : Result Observation := do
  let (report,regions) := result
  if let some fault := report.fault then throw fault
  let words := if report.ok then abi.integers true (report.outputs.toArray.map Prod.snd)
    else Array.replicate abi.outputs.size sentinel
  return ⟨report.ok,words,mutableRegions abi.arguments regions⟩

def observeReference (abi : HostCall) (p : Checked) (root : String) (fuel := 100000)
    (policy : RunPolicy := {}) : Result Observation := do
  abi.observe (← runHostObserved p root (abi.arguments.map (·.input)) fuel policy)

def reference (abi : HostCall) (p : Checked) (root : String) (fuel := 100000) : Result Json :=
  toJson <$> abi.observeReference p root fuel

def refused (abi : HostCall) : Json :=
  toJson (Observation.mk false (Array.replicate abi.outputs.size sentinel) (initialRegions abi.arguments))

end HostCall
end Vive.Compiler
