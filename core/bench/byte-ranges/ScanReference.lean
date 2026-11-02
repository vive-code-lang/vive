import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def expected (bytes : Array UInt8) (down : Bool) (start dest count : UInt64) : Array UInt8 × UInt64 := Id.run do
  let mut data := bytes
  let mut a := start
  let mut b := dest
  let mut n := count
  let mut value := 233
  for _ in [:data.size+2] do
    if n == 0 then break
    if down then
      a := a-1
      b := b-1
    let some byte := data[a.toNat]? | break
    value := byte.toUInt64
    if b.toNat ≥ data.size then break
    data := data.set! b.toNat byte
    if !down then
      a := a+1
      b := b+1
    n := n-1
  return (data, (((a*17+b)*31+n)*257+value)*2 + (if n == 0 then 1 else 0))

def main : IO Unit := do
  let prog ← Vive.Compiler.load "bench/byte-ranges/scan.vive"
  let mut cases := 0
  for len in [0,1,4,8,19,65] do
    let data := ((List.range len).map fun i => (i*17+i/8+43).toUInt8).toArray
    let pos := [0,1,2,7,len/2,len-1,len,len+1,0xffffffffffffffff].eraseDups
    for down in [false,true] do
      for a in pos do
        for b in pos do
          for n in [0,1,7,8,16,len/2,len,len+1,0xffffffffffffffff].eraseDups do
            let (want,h) := expected data down a.toUInt64 b.toUInt64 n.toUInt64
            let proc := if down then "observe_down" else "observe_up"
            let (r,mem) ← IO.ofExcept <| runHostObserved prog proc [.mutbytes ⟨data⟩,
              .word a.toUInt64,.word b.toUInt64,.word n.toUInt64]
            unless r.ok && r.word == some h && r.fault.isNone && r.allocationsAttempted == 0 &&
                mem.map ByteArray.data == #[want] do
              throw (IO.userError s!"{proc} {len} {a} {b} {n}: {repr r}; expected {h}")
            cases := cases+1
  IO.println s!"{cases} sequential Reference scans matched complete memory, refusal and register state"
