import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def checkCase (p : Checked) (name : String) (orig want : List UInt8)
    (args : List Nat) (written : Option Nat) : IO Unit := do
  let inputs := HostInput.mutbytes ⟨orig.toArray⟩ :: args.map (fun n => HostInput.word n.toUInt64)
  let (r, mem) ← IO.ofExcept (runHostObserved p name inputs)
  unless r.ok == written.isSome && r.word == written.map Nat.toUInt64 && r.fault.isNone &&
      r.allocationsAttempted == 0 && mem.map ByteArray.data == #[want.toArray] do
    throw (IO.userError s!"{name} {args}: {repr r}, expected {written}")

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/byte-ranges/ranges.vive"
  let data : List UInt8 := [0,255,0,255,0,17]
  for (first, count, width, hit) in
      [(2,2,2,1), (2,1,2,0), (4,2,2,0), (6,0,0,1), (7,0,0,0), (0,6,7,0), (1,0xffffffffffffffff,1,0)] do
    checkCase p "matches_prefix" data data [first,count,width] (some hit)
  let mut moves := 0
  let mut fills := 0
  for n in [0,1,2,7,8,9,17,31,33,65] do
    let orig := (List.range n).map (fun i => (i*17+i/8+91).toUInt8)
    let offsets := [0,1,7,8,n/2,n-1,n,n+1,0xffffffffffffffff].eraseDups
    for src in offsets do
      for dst in offsets do
        for count in [0,1,7,8,9,n-max src dst,n,n+1,0xffffffffffffffff].eraseDups do
          let valid := src+count ≤ n ∧ dst+count ≤ n
          let copied := (orig.drop src).take count
          let want := if valid then orig.take dst ++ copied ++ orig.drop (dst+count) else orig
          checkCase p "move_checked" orig want [src,dst,count] (if valid then some count else none)
          moves := moves+1
      for count in [0,1,7,8,9,n-src,n,0xffffffffffffffff].eraseDups do
        for value in [0,1,128,255,256,0xffffffffffffffff] do
          let valid := src+count ≤ n ∧ value ≤ 255
          let want := if valid then orig.take src ++ List.replicate count value.toUInt8 ++ orig.drop (src+count) else orig
          checkCase p "fill_checked" orig want [src,count,value] (if valid then some count else none)
          fills := fills+1
  IO.println s!"{moves} moves and {fills} fills matched Reference status and full memory"
