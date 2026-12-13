import Vive.Compiler.Load
import Vive.Compiler.Entries
import Vive.Core.Run

open Vive.Core

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def expect (p : Checked) (proc : String) (inputs : List HostInput)
    (state : List (List UInt8)) (out : Option UInt64) : IO Unit := do
  let (r, mem) ← IO.ofExcept (runHostObserved p proc inputs)
  unless r.ok == out.isSome && r.word == out && r.fault.isNone && r.allocationsAttempted == 0 &&
      mem.map ByteArray.data == (state.map List.toArray).toArray do
    throw (IO.userError s!"{proc}: {repr r}, expected {out}, buffers {mem.map ByteArray.data}")

def main : IO Unit := do
  let files ← Vive.Source.load "bench/byte-copy/copy.vive"
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let root := files.texts.head!.1
  let copy ← IO.ofExcept (Vive.Compiler.Entries.inFile p root "byte_copy" (Vive.Compiler.Entries.published files root))
  let mut calls := 0
  for n in [0,1,2,3,4,5,6,7,8,9,15,16,17,23,24,31,32,33,63,64,65,388] do
    let src := (List.range n).map (fun i => (i*17+3).toUInt8)
    for cap in [0,n-1,n,n+3] do
      let dst := List.replicate cap (0xa5 : UInt8)
      let accept := decide (n ≤ cap)
      let saved := if accept then src ++ dst.drop n else dst
      let written := if accept then some n.toUInt64 else none
      for proc in [copy, "scalar_copy"] do
        expect p proc [.bytes (bytes src), .mutbytes (bytes dst)] [src,saved] written
        calls := calls+1
      expect p "copy_adjacent" [.mutbytes (bytes (src++dst)), .word n.toUInt64, .word cap.toUInt64]
        [src++saved] written
      calls := calls+1
  expect p "copy_adjacent" [.mutbytes (bytes [3,5]), .word 0xffffffffffffffff, .word 2] [[3,5]] none
  IO.println s!"{calls+1} Reference copy outcomes and complete byte states matched"
