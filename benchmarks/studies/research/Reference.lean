import Vive.Compiler.Load
import Vive.Core.Reference.Host

open Vive.Core

/-- Force a fresh host lookup for every invocation in the unprepared control. -/
@[noinline] private def invoke (prog : Checked) (entry : HostEntry) (reuse : Bool) (input : UInt64) :
    Result RunReport := do
  let args := [HostInput.word input]
  if reuse then return (← entry.runObserved args).1
  return (← runHostObserved prog "repeated" args).1

def main (args : List String) : IO Unit := do
  let [source,mode,count] := args | throw <| IO.userError "expected source, prepared/fresh and calls"
  let calls := count.toNat!
  let prog ← Vive.Compiler.load source
  let entry ← IO.ofExcept <| prepareHostEntry prog "repeated"
  if mode == "lower-keys" then
    let inputs ← IO.mkRef prog
    let lowered ← IO.mkRef prog
    let start ← IO.monoNanosNow
    for _ in [:calls] do
      lowered.set (← IO.ofExcept <| lowerKeys (← inputs.get) "repeated")
    let elapsed := (← IO.monoNanosNow) - start
    let final ← IO.ofExcept <| prepareHostEntry (← lowered.get) "repeated"
    let (result, _) ← IO.ofExcept <| final.runObserved [.word 7]
    unless result.ok && result.word == some 1 do throw <| IO.userError "lowered procedure returned a wrong word"
    IO.println s!"{elapsed} 1 1"
    return
  if mode == "prepare-only" then
    let inputs ← IO.mkRef prog
    let last ← IO.mkRef entry
    let start ← IO.monoNanosNow
    for _ in [:calls] do
      last.set (← IO.ofExcept <| prepareHostEntry (← inputs.get) "repeated")
    let elapsed := (← IO.monoNanosNow) - start
    let (result, _) ← IO.ofExcept <| (← last.get).runObserved [.word 7]
    unless result.ok && result.word == some 1 do throw <| IO.userError "prepared entry returned a wrong word"
    IO.println s!"{elapsed} 1 1"
    return
  let reuse := mode == "prepared"
  let mut checksum : UInt64 := 0
  let mut successes := 0
  let start ← IO.monoNanosNow
  for i in [:calls] do
    let result ← IO.ofExcept <| invoke prog entry reuse (i % 128).toUInt64
    if result.fault.isSome then throw <| IO.userError s!"unexpected fault at {i}"
    if result.ok then
      let some word := result.word | throw <| IO.userError s!"missing result at {i}"
      checksum := checksum + word
      successes := successes + 1
  let elapsed := (← IO.monoNanosNow) - start
  let inputs := (List.range calls).map (· % 128)
  let successful := inputs.filter (· != 0)
  unless successes == successful.length && checksum == successful.length.toUInt64 do
    throw <| IO.userError s!"wrong call results {successes} {checksum}"
  IO.println s!"{elapsed} {checksum} {successes}"
