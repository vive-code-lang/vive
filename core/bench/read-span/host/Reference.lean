import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/read-span/host/entries.vive"
  let data : Array UInt64 := #[111,0xffffffffffffffff,9,81,222]
  let view := data.toSubarray 1 4
  for (v,n) in [(view,3),(data.toSubarray 4 4,0)] do
    let (r, regions) ← IO.ofExcept <| runHostObserved p "count_words" [.span v]
    unless r.word == some n && r.allocationsAttempted == 0 && regions.isEmpty do
      throw (IO.userError s!"count_words: {repr r}")
  for (i, want) in [(0,some 0xffffffffffffffff),(1,some 9),(2,some 81),(3,none),(0xffffffffffffffff,none)] do
    let (r, regions) ← IO.ofExcept <| runHostObserved p "read_at" [.span view,.word i]
    unless r.word == want && r.ok == want.isSome && r.fault.isNone &&
        r.allocationsAttempted == 0 && r.ownersCreated == 0 && r.ownersReleased.isEmpty &&
        r.elementsHeld == 0 && regions.isEmpty do throw (IO.userError s!"read_at: {repr r}")
  for (i,want) in [(0,0xffffffffffffffff),(1,9),(2,81),(3,81),(0x100000000,81),(0xffffffffffffffff,81)] do
    let (r, _) ← IO.ofExcept <| runHostObserved p "retry_cap" [.span view,.word i]
    unless r.word == some want do throw (IO.userError s!"retry_cap: {repr r}")
  let (empty, _) ← IO.ofExcept <| runHostObserved p "retry_cap" [.span (data.toSubarray 2 2),.word 0]
  unless !empty.ok && empty.outputs.isEmpty && empty.fault.isNone do throw (IO.userError "empty schedule")
  for mode in [0,1,2] do
    let (r, regions) ← IO.ofExcept <| runHostObserved p "mixed"
      [.span view,.span (data.toSubarray 2 3),.bytes ⟨#[37]⟩,.mutbytes ⟨#[8]⟩,.word mode]
    unless regions.map ByteArray.data == #[#[37],#[37]] && r.ok == (mode == 0) &&
        r.fault.isSome == (mode == 2) && r.outputs == (if mode == 0 then [("first",8),("length",3)] else []) &&
        r.allocationsAttempted == 0 do throw (IO.userError s!"mixed: {repr r}")
  IO.println "Word span offsets, lengths, refusals, faults, and byte write visibility agree."
