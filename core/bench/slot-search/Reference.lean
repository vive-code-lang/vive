import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/slot-search/probe.vive"
  let mut total := 0
  let top := 0xffffffffffffffff
  for n in [0,1,7,8,9,17,33] do
    for (mode,target) in [(0,0),(1,0),(2,0),(2,7),(2,n-1),(3,1)] do
      let occupied := (List.range n).filter (fun i =>
        mode == 1 || (mode == 2 && i == target) || (mode == 3 && i%8 == target%8))
      for lo in [0,1,7,n-1,n,n+1,top].eraseDups do
        for hi in [0,7,8,n-1,n,n+2,top].eraseDups do
          let first := occupied.find? (fun i => lo ≤ i && i < hi)
          let result := [(first.getD hi),((first.map (· ^^^ 90)).getD top),occupied.length]
          for via in [0,1,2] do
            let args := [n,mode,target,lo,hi,via].map (HostInput.word ·.toUInt64)
            let (r,_) ← IO.ofExcept (runHostObserved p "slot_probe" args)
            unless r.ok && r.fault.isNone && r.outputs.map Prod.snd == result.map Nat.toUInt64 do
              throw (IO.userError s!"unexpected search at {[n,mode,target,lo,hi,via]}: {repr r}")
            total := total+1
  IO.println s!"{total} interpreted owned/shared searches; full result, payload and live count matched"
