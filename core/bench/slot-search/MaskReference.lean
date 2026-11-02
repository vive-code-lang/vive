import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/slot-search/mask.vive"
  let mut runs := 0
  for cap in [0,1,7,8,9,63,64,65,95,129] do
    for flags in ([0,1,0x8000000000000000,0x5555555555555555,0xfedcba9876543210,0xffffffffffffffff] : List UInt64) do
      let used := (List.range cap).filter fun i => flags.toNat.testBit (i % 64)
      for start in [0,1,7,8,cap/2,cap-1,cap,cap+1,0xffffffffffffffff] do
        let wanted := (List.range 64).foldl (fun value k =>
          if used.contains (start+k) then value + 2^k else value) (0 : Nat)
        for via in [0,1,2] do
          let inputs := [cap.toUInt64,start.toUInt64,flags,via].map HostInput.word
          let (r,_) ← IO.ofExcept (runHostObserved p "mask_probe" inputs)
          unless r.ok && r.fault.isNone && r.outputs.map Prod.snd == [wanted.toUInt64,used.length.toUInt64] do
            throw (IO.userError s!"cap={cap} start={start} via={via}: {repr r}")
          runs := runs+1
  IO.println s!"{runs} interpreted owned/shared/aliased occupancy masks matched all bits and live counts"
