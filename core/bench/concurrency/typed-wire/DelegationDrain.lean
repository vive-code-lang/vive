-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Reference.Machine
import Vive.Values.Syntax
import Vive.Values.KeyLower
import Vive.Values.Parallel

/-! Run the two local drains of the actual specialized receiver, starting with
    the owned batch delivered by its provider. No foreign leaf is simulated. -/
open Vive.Values Vive.Values.Reference

private def slot (q : CheckedProc) (name : String) : IO Nat := do
  let some i := q.decl.slots.findIdx? (·.name == name) | throw <| IO.userError s!"missing {name}"
  return i

private def takeSite (q : CheckedProc) (storage : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let [site] := q.code.toList.zipIdx.filterMap (fun (ins, pc) => do
    let .step (.take buf item) yes no := ins | none
    guard (buf == storage)
    return (pc, item, yes, no)) | throw <| IO.userError "expected one take of this batch"
  return site

private abbrev State := Machine.Frame × Memory

private def step (p : Checked) (s : State) : IO State := do
  let policy := {maxElements := 0, denyAttempt := some 0 : RunPolicy}
  let .next f [] mem ← IO.ofExcept (Machine.advance p policy s.1 [] s.2)
    | throw <| IO.userError "unexpected machine return"
  return (f, mem)

private def runTo (p : Checked) (pc : Nat) : Nat → State → IO State
  | 0, _ => throw <| IO.userError "loop did not return to its take instruction"
  | n+1, s => if s.1.pc == pc then pure s else do runTo p pc n (← step p s)

private def checkWord (slots : Slots) (index : Nat) (expected : UInt64) : IO Unit := do
  let .word value ← IO.ofExcept (liveAt slots index) | throw <| IO.userError "missing word"
  unless value == expected do throw <| IO.userError s!"expected {expected}, got {value}"

private def checkBatch (slots : Slots) (index capacity count : Nat) : IO Unit := do
  let .buffer cap values ← IO.ofExcept (liveAt slots index) | throw <| IO.userError "missing batch"
  unless cap == capacity && values.size == count do throw <| IO.userError "wrong retained batch"

private def dataDrain (p : Checked) (q : CheckedProc) (words : List UInt64) (spare : Nat) : IO Unit := do
  let buf ← slot q "data"
  let result ← slot q "result"
  let (pc, item, yes, no) ← takeSite q buf
  let cap := words.length + spare
  let cells := (words.map Value.word).toArray
  let initial := (Array.replicate q.decl.slots.length none).set! buf (some (.buffer cap cells))
  let mut value : UInt64 := 17
  let mut s : State := (⟨q, pc, initial.set! result (some (.word value))⟩, {held := cap})
  let mut count := words.length
  for w in words.reverse do
    s ← step p s
    count := count - 1
    unless s.1.pc == yes do throw <| IO.userError "refused a live word"
    checkBatch s.1.slots buf cap count
    checkWord s.1.slots item w
    s ← runTo p pc q.code.size s
    value := value ^^^ w
    checkWord s.1.slots result value
    unless s.1.pc == pc && s.1.slots[item]!.isNone do throw <| IO.userError "wrong loop continuation"
  s ← step p s
  unless s.1.pc == no && s.2.held == cap && s.2.attempts == 0 do throw <| IO.userError "empty take did not exit"
  checkBatch s.1.slots buf cap 0
  checkWord s.1.slots result value

private def grantDrain (p : Checked) (q : CheckedProc) (id : UInt64) (cap : Nat) : IO Unit := do
  let buf ← slot q "batch"
  let (pc, item, yes, no) ← takeSite q buf
  let blank : Slots := Array.replicate q.decl.slots.length none
  let slots := blank.set! buf (some (.buffer cap #[.record [.word id]]))
  let (withGrant, mem) ← step p (⟨q, pc, slots⟩, {held := cap})
  let .record [.word received] ← IO.ofExcept (liveAt withGrant.slots item)
    | throw <| IO.userError "missing transferred receiver"
  unless withGrant.pc == yes && received == id do throw <| IO.userError "wrong received identity"
  checkBatch withGrant.slots buf cap 0
  -- Re-enter after the receiver finishes the data channel and consumes the handle.
  let (empty, mem) ← step p ({withGrant with pc, slots := withGrant.slots.set! item none}, mem)
  unless empty.pc == no do throw <| IO.userError "empty courier did not exit"
  let (released, mem) ← step p (empty, mem)
  unless released.slots[buf]!.isNone && mem.held == 0 && mem.attempts == 0 do
    throw <| IO.userError "empty courier batch was not released"

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected delegate_receiver.vive"
  let src ← IO.ofExcept <| parseForCheck (← readInput file).texts
  let lower ← IO.ofExcept <| prepareSourceLowering src
  let p ← IO.ofExcept <| lower "net"
  let some root := p.findProc? "net" | throw <| IO.userError "missing net"
  let [gate] := Parallel.gates root | throw <| IO.userError "expected one dispatch"
  let site ← IO.ofExcept <| Parallel.site root gate
  let some q := p.findProc? site.right.name | throw <| IO.userError "missing receiver"
  for spare in [0, 1, 8] do
    for words in [[], [0], [17], [UInt64.ofNat (2^64-1)], [1,7,9], [1,3,7,15,31]] do
      dataDrain p q words spare
  for cap in [1, 2, 9] do
    for id in [0, 17, UInt64.ofNat (2^64-1)] do grantDrain p q id cap
  IO.println "18 word drains and 9 receiver batches ran in the checked worker"
