import Vive.Compiler.Opt.ProbeCase
import Vive.Core.Reference.WordEntry

namespace Vive.Compiler.Opt
open Core Lean

private def nibble (c : Char) : Result Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
  throw "expected a hexadecimal byte"

private def bytes (text : String) : Result ByteArray := do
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
    words := words.push (← Reference.parseWordInput (text.extract start stop))
    if text.atEnd stop then break
    start := text.next stop
  return words

/-- The values shared by Reference and a generated C probe. -/
inductive ProbeValue where
  | word (rep : IntRep) (n : UInt64)
  | bytes (data : ByteArray) (writable : Bool)
  | span (data : Array UInt64)

structure ProbeArgument where
  name : String
  value : ProbeValue

def ProbeArgument.input (a : ProbeArgument) : HostInput :=
  match a.value with
  | .word _ n => .word n
  | .bytes data writable => if writable then .mutbytes data else .bytes data
  | .span data => .span data.toSubarray

def ProbeArgument.word? (a : ProbeArgument) : Option UInt64 :=
  match a.value with
  | .word _ n => some n
  | _ => none

def ProbeArgument.byteRegion (a : ProbeArgument) : Option Bool :=
  match a.value with
  | .bytes _ writable => some writable
  | _ => none

def ProbeArgument.prepare (s : Slot) (text : String) : Result ProbeArgument := do
  if let some d := s.ty.intDomain? then
    let n ← Reference.parseIntInput s.ty text
    return ⟨s.name,.word d.rep n⟩
  match s.ty with
  | .bytes | .mutbytes | .packedBytes .. =>
    unless text.startsWith "hex:" do throw s!"{s.name} expects hex: followed by byte pairs"
    let data ← bytes (text.drop 4)
    return ⟨s.name,.bytes data s.ty.isExclusiveView⟩
  | .span =>
    unless text.startsWith "span:" do throw s!"{s.name} expects span: followed by comma-separated words"
    return ⟨s.name,.span (← span (text.drop 5))⟩
  | _ => throw s!"{s.name}: use an external oracle for {s.ty.spelling} inputs"

structure ProbeABI where
  arguments : List ProbeArgument
  outputs : Array (String × IntRep)

def ProbeABI.prepare (p : Checked) (root : String) (inputs : List String) : Result ProbeABI := do
  let d := (← p.entry root).decl
  let outputs ← d.hostSuccessResults
  unless outputs.all (fun (s,_) => s.ty.intDomain?.isSome && d.isFreshSuccessResult s) do
    throw "use an external oracle for this result ABI"
  let live := d.args.filter (·.live)
  unless live.length == inputs.length do throw (inputArityError root (live.map (·.name)) inputs.length)
  let args ← (live.zip inputs).mapM fun (s,text) => ProbeArgument.prepare s text
  return ⟨args,outputs.toArray.map fun (s,_) => (s.name,s.ty.intDomain?.get!.rep)⟩

/-- The output pointers are observable on both exits. On refusal the caller
    expects to find the sentinel it wrote before the call. -/
structure ProbeObservation where
  ok : Bool
  words : Array Int
  regions : Array (Array Nat)

private def sentinel : Int := 2^64 - 1

private def ProbeObservation.status (o : ProbeObservation) : String :=
  if o.ok then "ok" else "err"

instance : ToJson ProbeObservation where
  toJson o := Id.run do
    if !o.ok && o.words.any (· != sentinel) then
      return Json.mkObj [("status",toJson "clobbered"),("outputs",toJson o.words)]
    let result := if !o.ok then Json.null else
      if o.words.size == 1 then toJson o.words[0]! else toJson o.words
    return Json.mkObj ([("status",toJson o.status),("result",result)] ++
      (if o.regions.isEmpty then [] else [("mutableBytes",toJson o.regions)]))

private def ProbeABI.integers (abi : ProbeABI) (ok : Bool) (values : Array UInt64) : Array Int :=
  values.mapIdx fun i raw =>
    let rep := abi.outputs[i]!.2
    let value := rep.decode raw
    if !ok && value == rep.decode 0xffffffffffffffff then sentinel else value

def ProbeABI.observe (abi : ProbeABI) (result : RunReport × Array ByteArray) : Result ProbeObservation := do
  let (report,regions) := result
  if let some fault := report.fault then throw fault
  let words := if report.ok then abi.integers true (report.outputs.toArray.map Prod.snd)
    else Array.replicate abi.outputs.size sentinel
  let mutableBytes := ((abi.arguments.filterMap (·.byteRegion)).zip regions.toList).filterMap
    fun (writable,data) => if writable then some (data.data.map UInt8.toNat) else none
  return ⟨report.ok,words,mutableBytes.toArray⟩

def ProbeABI.observeReference (abi : ProbeABI) (p : Checked) (root : String) (fuel := 100000) : Result ProbeObservation := do
  abi.observe (← runHostObserved p root (abi.arguments.map (·.input)) fuel)

def ProbeABI.reference (abi : ProbeABI) (p : Checked) (root : String) (fuel := 100000) : Result Json :=
  toJson <$> abi.observeReference p root fuel

def ProbeABI.refused (abi : ProbeABI) : Json :=
  let regions := abi.arguments.filterMap fun a => match a.input with
    | .mutbytes data => some (data.data.map UInt8.toNat) | _ => none
  toJson (ProbeObservation.mk false (Array.replicate abi.outputs.size sentinel) regions.toArray)

private def differingIndex? [BEq α] (xs ys : Array α) : Option Nat := Id.run do
  for i in [:max xs.size ys.size] do
    if xs[i]? != ys[i]? then return some i
  return none

/-- Compare exits, then output pointers in declaration order, then writable
    regions in argument order. Slot names survive removal of other formals. -/
def ProbeABI.firstDifference (abi : ProbeABI) (expected actual : ProbeObservation) : Option ProbeDifference := Id.run do
  if expected.ok != actual.ok then
    return some ⟨[toJson "status"],"status",toJson expected.status,toJson actual.status⟩
  if let some i := differingIndex? expected.words actual.words then
    let (field,kind) := if expected.ok then ("result","value") else ("refusal","clobbered")
    let name := (abi.outputs[i]?.map (toJson ·.1)).getD (toJson i)
    return some ⟨[toJson field,name],kind,toJson expected.words[i]?,toJson actual.words[i]?⟩
  if let some i := differingIndex? expected.regions actual.regions then
    let slots := abi.arguments.filter (·.byteRegion == some true)
    let name := (slots[i]?.map (toJson ·.name)).getD (toJson i)
    let path := [toJson "mutableBytes",name]
    if let (some xs,some ys) := (expected.regions[i]?,actual.regions[i]?) then
      if let some j := differingIndex? xs ys then
        return some ⟨path ++ [toJson j],"value",toJson xs[j]?,toJson ys[j]?⟩
    return some ⟨path,"value",toJson expected.regions[i]?,toJson actual.regions[i]?⟩
  return none

private def ProbeABI.readExpected? (abi : ProbeABI) (j : Json) : Option ProbeObservation := do
  let status ← (j.getObjValAs? String "status").toOption
  let result ← (j.getObjVal? "result").toOption
  let words ← if status == "err" then some (Array.replicate abi.outputs.size sentinel)
    else if let .ok n := result.getInt? then some #[n] else (fromJson? result).toOption
  let regions := (j.getObjValAs? (Array (Array Nat)) "mutableBytes").toOption.getD #[]
  let o : ProbeObservation := ⟨status == "ok",words,regions⟩
  guard (toJson o == j)
  return o

def ProbeABI.expectedDifference (abi : ProbeABI) (j : Json) (actual : ProbeObservation) : Option ProbeDifference :=
  if let some expected := abi.readExpected? j then abi.firstDifference expected actual
  else some ⟨[],"shape",j,toJson actual⟩

def ProbeABI.native (abi : ProbeABI) (output : String) : Result (ProbeObservation × Nat) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let words ← (rest.take abi.outputs.size).mapM Reference.parseWordInput
  let regions ← (rest.drop abi.outputs.size).mapM fun text => do
    return (← bytes text).data.map UInt8.toNat
  return (⟨status == "1",abi.integers (status == "1") words.toArray,regions.toArray⟩,ns)

end Vive.Compiler.Opt
