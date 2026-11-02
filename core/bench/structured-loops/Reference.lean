import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected a loop source")
  let program ← Vive.Compiler.load source
  let progress ← IO.ofExcept <| prepareHostEntry program "progress"
  let (finished,_) ← IO.ofExcept <| progress.runObserved [.word 0xffffffffffffffff]
  unless finished.ok && finished.outputs.map Prod.snd == [23] do
    throw (IO.userError "progress loop returned a different result")
  let .error "value execution exhausted its instruction fuel" := progress.runObserved [.word 0] 4096
    | throw (IO.userError "stalled counter reached a terminal state")
  let entry ← IO.ofExcept <| prepareHostEntry program "observe"
  for len in [0,1,7,31,32,33] do
    let bytes := ((List.range len).map fun i => (17*i+29).toUInt8).toArray
    for start in ([0,5,30,31,32,0xffffffffffffffff] : List UInt64) do
      for pc in ([0,1,2] : List UInt64) do
        for delta in ([0,3,40,0xffffffffffffffff] : List UInt64) do
          for behavior in ([0,1,2] : List UInt64) do
            let words := [start,pc,5,delta,behavior]
            let (r,mem) ← IO.ofExcept <| entry.runObserved (.mutbytes ⟨bytes⟩ :: words.map HostInput.word)
            let results := if r.ok then r.outputs.map Prod.snd else List.replicate 4 0xdeadd00d
            let row := [len.toUInt64] ++ words ++ ([if r.ok then 1 else 0] : List UInt64) ++ results ++
              mem[0]!.data.toList.map UInt8.toUInt64
            IO.println (String.intercalate " " (row.map toString))
