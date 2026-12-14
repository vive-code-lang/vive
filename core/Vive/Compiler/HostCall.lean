-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.InputArity
import Vive.Core.ByteLiterals.Hex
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

def decodeHex (text : String) : Result ByteArray :=
  loop 0 (ByteArray.emptyWithCapacity (text.utf8ByteSize / 2))
where
  loop (pos : String.Pos) (result : ByteArray) :=
    if stop : text.atEnd pos then .ok result else
    let low := text.next' pos stop
    if last : text.atEnd low then .error "hex input needs two digits per byte" else
    match inline (ByteLiterals.hex (text.get' pos stop)), inline (ByteLiterals.hex (text.get' low last)) with
    | some hi, some lo => loop (text.next' low last) (result.push (hi * 16 + lo).toUInt8)
    | _, _ => .error "expected a hexadecimal byte"
  termination_by text.utf8ByteSize - pos.byteIdx
  decreasing_by
    exact Nat.sub_lt_sub_left (Nat.gt_of_not_le (mt decide_eq_true stop))
      (Nat.lt_trans (text.lt_next pos) (text.lt_next (text.next pos)))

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
  | object (shape : ObjectShape) (data : Reference.Value)

structure Argument where
  name : String
  value : Value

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
  | .bytes | .mutbytes | .packedBytes .. | .view .. =>
    unless text.startsWith "hex:" do throw s!"{s.name} expects hex: followed by byte pairs"
    let data ← (decodeHex (text.drop 4)).mapError fun why => s!"{s.name}: {why}"
    return ⟨s.name,.bytes data s.ty.isExclusiveView⟩
  | .span =>
    unless text.startsWith "span:" do throw s!"{s.name} expects span: followed by comma-separated words"
    return ⟨s.name,.span (← span (text.drop 5))⟩
  | _ => throw s!"{s.name}: use an external oracle for {s.ty.spelling} inputs"

def windowStride (records : List Record) : Ty → Result Nat
  | .view _ elem => (ObjectShape.layoutOf records elem).map (·.size)
  | _ => pure 1

/-- Raw bytes arrive in storage order. Typed windows count complete elements. -/
def Argument.bind (a : Argument) (records : List Record) (ty : Ty) (regions : Array ByteArray) :
    Result (Reference.Value × Array ByteArray) := do
  let atom := fun (x : HostInput) => x.bindAtom ty regions
  match a.value with
  | .word _ n => atom (.word n)
  | .boolean b => atom (.boolean b)
  | .fp p bits => atom (.fp p bits)
  | .span data => atom (.span data.toSubarray)
  | .object _ value => return (value,regions)
  | .bytes data writable =>
    unless ty.isTypedView do return ← atom (if writable then .mutbytes data else .bytes data)
    let stride ← windowStride records ty
    unless data.size % stride == 0 do throw s!"{a.name} needs whole {stride}-byte elements"
    return (.byteView ⟨regions.size,0,data.size / stride⟩,regions.push data)

end HostCall

/-- Prepared inputs and the public order of both exits. -/
structure HostCall where
  arguments : List HostCall.Argument
  results : HostResults
  edits : List (Slot × Nat)
  label : String → String

namespace HostCall

def prepareWith (p : Checked) (root : String) (inputs : List α)
    (read : Slot → α → Result Argument) : Result HostCall := do
  let d := (← p.entry root).decl
  let exits := d.hostResults (← d.hostEntryResults (objects := true))
  let label := d.hostLabel
  let live := d.args.filter (·.live)
  unless live.length == inputs.length do throw (inputArityError d.sourceName (live.map (label ·.name)) inputs.length)
  let args ← (live.zip inputs).mapM fun (s,value) => read {s with name := label s.name} value
  return ⟨args,exits,d.args.zipIdx.filter (·.1.hostEdit),label⟩

/-- Values from just the selected exit and all persistent edits. -/
structure Observation where
  ok : Bool
  values : Array Json
  edits : Array (String × Json)
  regions : Array (Array Nat)

def Observation.status (o : Observation) := if o.ok then "ok" else "err"

instance : ToJson Observation where
  toJson o :=
    let payload := if o.values.size == 1 then o.values[0]! else Json.arr o.values
    Json.mkObj ([("status",toJson o.status),("result",if o.ok then payload else .null)] ++
      (if o.ok || o.values.isEmpty then [] else [("error",payload)]) ++
      (if o.edits.isEmpty then [] else [("edits",Json.mkObj o.edits.toList)]) ++
      (if o.regions.isEmpty then [] else [("mutableBytes",toJson o.regions)]))

def invoke (abi : HostCall) (entry : HostEntry) (fuel : Nat) (policy : RunPolicy) :
    Result (Reference.Machine.Stop × Reference.Memory) := do
  let (args, memory) ← entry.bindWith abi.arguments (fun s a => a.bind entry.program.records s.ty)
  entry.invoke args policy fuel memory

end HostCall
end Vive.Compiler
