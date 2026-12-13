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

def domainLabel (names : String → Option String) (t : Ty) (d : IntDomain) :=
  let range := s!"{d.lo}..={d.hi}"
  let label := match t with
    | .integer i => i.name?.elim (some i.spelling) names
    | _ => some t.spelling
  label.elim range fun n => s!"{n} ({range})"

private def decodeInt (t : Ty) (d : IntDomain) (text : String) (names : String → Option String) : Result UInt64 := do
  if t == .word then return ← decodeWord text
  let some n := decimalInt? text | throw s!"expected a decimal {domainLabel names t d}, got '{text}'"
  unless d.contains n do throw s!"'{text}' is outside {domainLabel names t d}"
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

def Argument.prepare (s : Slot) (text : String) (names : String → Option String := fun _ => none) : Result Argument := do
  if let some d := s.ty.intDomain? then
    let n ← decodeInt s.ty d text names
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

structure Field where
  name : String
  index : Nat
  rep : IntRep
  deriving Inhabited

def fields (label : String → String) (slots : List (Slot × Nat)) : Result (Array Field) :=
  slots.toArray.mapM fun (s,i) => do
    let some rep := s.ty.hostResultRep? | throw "use an external oracle for this result ABI"
    return ⟨label s.name,i,rep⟩

def Field.read (f : Field) (slots : Reference.Slots) : Result Int := do
  return f.rep.decode (← Reference.readScalar slots f.index)

end HostCall

/-- Prepared inputs and ordered result slots for one checked entry. -/
structure HostCall where
  arguments : List HostCall.Argument
  outputs : Array HostCall.Field
  errors : Array HostCall.Field
  edits : Array HostCall.Field

namespace HostCall

def prepareWith (p : Checked) (root : String) (inputs : List α)
    (read : Slot → α → Result Argument) : Result HostCall := do
  let d := (← p.entry root).decl
  let exits := d.hostResults (← d.hostEntryResults)
  let label := d.hostLabel
  let outputs ← fields label exits.yes
  let errors ← fields label exits.no
  let edits ← fields label (d.args.zipIdx.filter (·.1.hostEdit))
  let live := d.args.filter (·.live)
  unless live.length == inputs.length do throw (inputArityError d.sourceName (live.map (label ·.name)) inputs.length)
  let args ← (live.zip inputs).mapM fun (s,value) => read {s with name := label s.name} value
  return ⟨args,outputs,errors,edits⟩

def prepare (p : Checked) (root : String) (inputs : List String) : Result HostCall :=
  prepareWith p root inputs (fun s x => Argument.prepare s x)

/-- In pointer mode a refused call must leave the caller's sentinels intact. -/
structure Observation where
  ok : Bool
  words : Array Int
  errors : Array Int
  regions : Array (Array Nat)
  edits : Array (String × Int)

def sentinel : Int := 2^64 - 1

def Observation.status (o : Observation) : String :=
  if o.ok then "ok" else "err"

/-- Present the selected payload and edits of a checked host call. -/
def describe (ok : Bool) (values : Array Json) (edits : Array (String × Json))
    (regions : Array (Array Nat)) : Json :=
  let payload := if values.size == 1 then values[0]! else Json.arr values
  Json.mkObj ([("status",toJson (if ok then "ok" else "err")),("result",if ok then payload else .null)] ++
    (if ok || values.isEmpty then [] else [("error",payload)]) ++
    (if edits.isEmpty then [] else [("edits",Json.mkObj edits.toList)]) ++
    (if regions.isEmpty then [] else [("mutableBytes",toJson regions)]))

instance : ToJson Observation where
  toJson o := Id.run do
    if !o.ok && o.words.any (· != sentinel) then
      return Json.mkObj [("status",toJson "clobbered"),("outputs",toJson o.words)]
    return describe o.ok ((if o.ok then o.words else o.errors).map toJson)
      (o.edits.map fun (n,v) => (n,toJson v)) o.regions

def withheld (abi : HostCall) : Array Int :=
  if abi.errors.isEmpty then Array.replicate abi.outputs.size sentinel else #[]

def mutableRegions (writable : List Bool) (regions : Array ByteArray) : Array (Array Nat) :=
  (writable.zip regions.toList).filterMap (fun (writable,data) =>
    if writable then some (data.data.map UInt8.toNat) else none) |>.toArray

def invoke (abi : HostCall) (entry : HostEntry) (fuel : Nat) (policy : RunPolicy) :
    Result (Reference.Machine.Stop × Reference.Memory) := do
  let (args, memory) ← entry.bind (abi.arguments.map Argument.input)
  entry.invoke args policy fuel memory

def observe (abi : HostCall) (stop : Reference.Machine.Stop) (regions : Array ByteArray) : Result Observation :=
  match stop with
  | .fault reason => .error reason
  | .returned ok slots => do
    let words ← if ok then abi.outputs.mapM (·.read slots) else pure abi.withheld
    let errors ← if ok then pure #[] else abi.errors.mapM (·.read slots)
    let edits ← abi.edits.mapM fun f => do return (f.name, ← f.read slots)
    return ⟨ok,words,errors,mutableRegions (abi.arguments.filterMap (·.byteRegion)) regions,edits⟩

def observeReference (abi : HostCall) (p : Checked) (root : String) (fuel := 100000)
    (policy : RunPolicy := {}) : Result Observation := do
  let entry ← prepareHostEntry p root
  let (stop, mem) ← abi.invoke entry fuel policy
  abi.observe stop (mem.regions.drop entry.program.byteData.size)

def reference (abi : HostCall) (p : Checked) (root : String) (fuel := 100000) : Result Json :=
  toJson <$> abi.observeReference p root fuel

end HostCall
end Vive.Compiler
