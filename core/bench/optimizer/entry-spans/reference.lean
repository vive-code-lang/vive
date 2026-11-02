import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let p ← Vive.Compiler.load (args.head?.getD "bench/optimizer/entry-spans/frames.vive")
  let data := ((List.range 20).map fun i => UInt64.ofNat (20-i)).toArray
  let mut calls := 0
  for n in [:13] do
    let words := data.toSubarray (20-n) 20
    for k in [:2] do
      let bytes : ByteArray := if k == 0 then ⟨#[]⟩ else ⟨#[53]⟩
      for mode in ([0,1,2] : List UInt64) do
        let (r, regions) ← IO.ofExcept (runHostObserved p "frame" [.word mode,.mutbytes bytes,.span words])
        let written := k != 0 && n > 4
        let value := if written then ⟨#[words[4]!.toUInt8]⟩ else bytes
        let outputs := if written && mode == 0 then [("sum",words[2]!+words[1]!),("echo",words[4]!)] else []
        unless regions.map ByteArray.data == #[value.data] && r.outputs == outputs &&
            r.ok == (written && mode == 0) && r.fault.isSome == (written && mode == 2) do
          throw (IO.userError s!"frame: {n} {k} {mode}: {repr r}")
        calls := calls+1
      let (before, regions) ← IO.ofExcept (runHostObserved p "written_first" [.mutbytes bytes,.span words])
      let expect := if k != 0 && n > 4 then some (words[4]!+words[2]!+words[1]!) else none
      unless before.word == expect && before.fault.isNone &&
          regions.map ByteArray.data == #[if k == 0 then #[] else #[19]] do
        throw (IO.userError s!"prior byte write: {repr before}")
      calls := calls+1
    let (large, _) ← IO.ofExcept (runHostObserved p "huge" [.span words])
    let (recovered, _) ← IO.ofExcept (runHostObserved p "recover" [.span words])
    let value : UInt64 := if n == 0 then 37 else if n < 3 then words[0]! else words[0]!+words[2]!+words[1]!
    unless !large.ok && large.fault.isNone && recovered.word == some value do throw (IO.userError "extreme or recovered prefix")
    calls := calls+2
  IO.println s!"{calls} reference calls agree on returned words, faults and visible byte writes."
