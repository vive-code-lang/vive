import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/packed-bytes/probe.vive"
  let mut cases := 0
  for n in [0,1,7,8,9,16,31,64,65] do
    for start in [0,3,7] do
      let data := (List.range (n+start)).map (fun i => (i*47+i/4*17).toUInt8)
      for dst in [0,1,7] do
        for cap in [dst+n, dst+n-1, dst+n+5].eraseDups do
          let orig := List.replicate cap (0xb9 : UInt8)
          for (s, count, offset) in [(start,n,dst), (0xffffffffffffffff,n,dst),
              (start,0xffffffffffffffff,dst),(start,n,0xffffffffffffffff)] do
            let valid := s+count ≤ data.length ∧ offset+count ≤ orig.length
            for deny in [none, some 0] do
              let ok := decide valid && (deny.isNone || count == 0)
              let want := if ok then orig.take offset ++ (data.drop s).take count ++ orig.drop (offset+count) else orig
              let (r,views) ← IO.ofExcept <| runHostObserved p "packed_roundtrip"
                [.bytes ⟨data.toArray⟩, .mutbytes ⟨orig.toArray⟩, .word s.toUInt64, .word count.toUInt64, .word offset.toUInt64]
                100000 {denyAttempt := deny}
              let outputs := if ok then [("written",count.toUInt64)] else []
              unless r.fault.isNone && r.ok == ok && r.outputs == outputs &&
                  views.map ByteArray.data == #[data.toArray,want.toArray] do
                throw (IO.userError s!"{[s,count,offset,cap]} {repr deny}: {repr r}")
              cases := cases + 1
  IO.println s!"{cases} interpreted packed writes matched status, source, output count and whole destination"
