import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def expect (p : Checked) (name : String) (inputs : List HostInput) (want : Option UInt64)
    (after : List (List UInt8)) (allocations : Nat := 0) (fault := false) : IO Unit := do
  let (r, memory) ← IO.ofExcept (runHostObserved p name inputs)
  unless r.ok == want.isSome && r.word == want && r.fault.isSome == fault &&
      r.allocationsAttempted == allocations && r.ownersCreated == allocations &&
      r.ownersReleased.size == allocations && (List.range allocations).all r.ownersReleased.contains &&
      r.elementsHeld == 0 &&
      memory.map ByteArray.data == (after.map List.toArray).toArray do
    throw (IO.userError s!"{name}: {repr r}, external memory {memory.map ByteArray.data}")

private def denied (src reason : String) : IO Unit := do
  match Vive.Compiler.fromFiles {texts := [("invalid-window.vive", src)]} with
  | .error message => unless (message.splitOn reason).length > 1 do throw (IO.userError message)
  | .ok _ => throw (IO.userError s!"expected '{reason}'")

private def checkPng (source : String) : IO Unit := do
  let client := "proc picture in input:bytes prev:bytes dest:mutbytes kind:word bpp:word out?:word ok = out err =\n  call png_unfilter input[1,3] prev[1,3] dest[2,3] kind bpp out else no\n  return ok\nno:\n  return err\nend\n"
  let files ← Vive.Source.load source
  let p ← IO.ofExcept <| Vive.Compiler.fromFiles {files with texts := files.texts ++ [("picture.vive", client)]}
  let src : List UInt8 := [250,3,5,7,90]
  let prev : List UInt8 := [91,40,10,90,92]
  let dest : List UInt8 := [18,27,0,0,0,36]
  let rows : List (List UInt8) := [[3,5,7], [3,8,15], [43,15,97], [23,21,62], [43,15,97]]
  for (row, kind) in rows.zipIdx do
    expect p "picture" [.bytes (bytes src), .bytes (bytes prev), .mutbytes (bytes dest), .word kind.toUInt64, .word 1]
      (some 3) [src, prev, [18,27] ++ row ++ [36]]
  expect p "picture" [.bytes (bytes src), .bytes (bytes prev), .mutbytes (bytes [18,27,0,0]), .word 0, .word 1]
    none [src, prev, [18,27,0,0]]
  IO.println "PNG: all five actual unfilter modes matched on nonzero-offset row windows; truncated output was untouched"

def main (args : List String) : IO Unit := do
  let windows ← Vive.Compiler.load "bench/byte-windows/native.vive"
  let original := [10,20,30,40,50]
  for i in [0,2,5] do
    expect windows "empty_whole" [.mutbytes (bytes original), .word i] (some 85) [original]
  for i in [6,0xffffffffffffffff] do
    expect windows "empty_whole" [.mutbytes (bytes original), .word i] none [original]
  let split ← Vive.Compiler.load "bench/byte-windows/split-at.vive"
  let data := HostInput.mutbytes (bytes [10,20,30,40,50])
  expect split "swap_adjacent" [data, .word 2] (some 2) [[30,40,10,20,50]]
  expect split "swap_adjacent" [data, .word 3] none [[10,20,30,40,50]]
  expect split "swap_adjacent" [data, .word 0xffffffffffffffff] none [[10,20,30,40,50]]
  expect split "swap_adjacent" [.mutbytes (bytes []), .word 0] (some 0) [[]]
  expect split "swap_after" [data, .word 2, .word 3] (some 2) [[40,50,30,10,20]]
  expect split "swap_after" [data, .word 2, .word 1] none [[10,20,30,40,50]]
  expect split "swap_after" [data, .word 2, .word 0xffffffffffffffff] none [[10,20,30,40,50]]
  let visitor ← Vive.Compiler.load "bench/byte-windows/visitor.vive"
  let edits ← IO.ofExcept <| prepareHostEntry visitor "paint_range"
  let cases : List (List UInt8 × Nat × Nat × Nat × List UInt64 × List UInt8) := [
    ([0,17], 0, 3, 0, [0,7,2,18], [9,9]),
    ([170,16], 0, 1, 1, [0,19,1,1], [9,16])]
  for (before,first,count,stop,words,after) in cases do
    let (r, mem) ← IO.ofExcept <| edits.runObserved
      [.mutbytes (bytes before), .word first.toUInt64, .word count.toUInt64, .word 9, .word stop.toUInt64] 400
    unless r.ok && r.fault.isNone && r.outputs.map (·.2) == words && mem.toList.map (fun b => b.data.toList) == [after] do
      throw <| IO.userError s!"byte visitor did not preserve its outcome or caller storage: {repr r}"
  let p ← Vive.Compiler.load "bench/byte-windows/reference.vive"
  let original : List UInt8 := [10,20,30,40,50,60,70]
  let tags : List UInt8 := [79,75,79,0]
  for (at_,n,result) in ([(0,2,some 1),(1,2,some 0),(2,2,some 3),(2,1,some 4),
      (4,0,some 2),(3,2,none)] : List (UInt64 × UInt64 × Option UInt64)) do
    expect p "tag" [.mutbytes (bytes tags),.word at_,.word n] result [tags]
  let full := HostInput.mutbytes (bytes original)
  let nested := fun (mode : UInt64) => [full, .word 2, .word 4, .word mode]
  expect p "nested" (nested 0) (some 13) [[201,20,161,18,52,60,70]] 1
  expect p "nested" (nested 1) none [[203,20,177,18,52,60,70]] 1
  expect p "nested" (nested 2) none [[10,20,30,18,52,60,70]] 1 true
  expect p "nested" [full, .word 2, .word 1, .word 0] none [[203,20,177,40,50,60,70]]
  for (s,n,ok) in ([(0,7,true),(1,6,true),(2,0,true),(7,0,true),(7,1,false),(8,0,false),
      (0xffffffffffffffff,0,false),(1,0xffffffffffffffff,false),(0xffffffffffffffff,0xffffffffffffffff,false)] : List (UInt64 × UInt64 × Bool)) do
    expect p "extent" [.bytes (bytes original), .word s, .word n] (if ok then some n else none)
      [original] (if ok then 1 else 0)
  expect p "extent" [.bytes (bytes []), .word 0, .word 0] (some 0) [[]] 1
  expect p "nested_empty" [.bytes (bytes original), .word 2, .word 3, .word 0] (some 0) [original] 1
  expect p "nested_empty" [.bytes (bytes original), .word 7, .word 0, .word 0] (some 0) [original] 1
  expect p "nested_empty" [.bytes (bytes original), .word 7, .word 0, .word 1] none [original]
  -- A bad second window skips a callee that would allocate, and leaves the owner with the caller on its refusal path.
  let input : List UInt8 := [5,6]
  let dst : List UInt8 := [7,8,9]
  expect p "preflight" [.bytes (bytes input), .mutbytes (bytes dst), .word 1, .word 1] (some 17) [input,[7,1,9]] 2
  expect p "preflight" [.bytes (bytes input), .mutbytes (bytes dst), .word 3, .word 1] (some 91) [input,dst] 1
  expect p "preflight" [.bytes (bytes [5]), .mutbytes (bytes dst), .word 0, .word 1] (some 91) [[5],dst] 1
  -- The first actual is also the later windows' offset. The callee resets it, which the returning caller observes.
  expect p "shared" [.mutbytes (bytes [10,20,30,40]), .word 1] (some 50) [[50,20,30,40]]
  expect p "mixed" [.mutbytes (bytes [10,20,30,40]), .word 1] (some 74) [[74,20,30,40]]
  expect p "logical_edge" [.mutbytes (bytes [10,20,30,40]), .word 1, .word 1] (some 9) [[10,111,30,40]]
  expect p "logical_edge" [.mutbytes (bytes [10,20,30,40]), .word 1, .word 0] none [[10,20,30,40]]
  let sibling ← Vive.Compiler.load "bench/byte-windows/native.vive"
  let full := HostInput.mutbytes (bytes original)
  expect sibling "siblings" [full, .word 0] (some 11) [[10,20,81,91,50,60,70]]
  expect sibling "siblings" [full, .word 1] none [[10,20,81,91,50,60,70]]
  expect sibling "siblings" [.mutbytes (bytes [10,20,30,40]), .word 0] none [[10,20,30,40]]
  expect sibling "empty_siblings" [.mutbytes (bytes [])] (some 0) [[]]
  let bad := "private proc conflict in a:bytes b:mutbytes ok = err =\n  return ok\nend\nproc rejected in a:mutbytes ok = err =\n  call conflict a[0,2] a[1,1] else no\n  return ok\nno:\n  return err\nend\n"
  denied bad "duplicate slot in call"
  let readonly := "private proc writer in a:mutbytes ok = err =\n  return ok\nend\nproc rejected in a:bytes ok = err =\n  call writer a[0,0] else no\n  return ok\nno:\n  return err\nend\n"
  denied readonly "expected mutbytes, found bytes"
  IO.println "byte windows: shared reads, nested write/refusal/fault, scoped restoration, preflight and affine custody passed"
  if let [png] := args then checkPng png
