import Vive.Values.Run

open Vive.Values

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def verify (p : Checked) (name : String) (args : List HostInput)
    (result : Option UInt64) (after : List (List UInt8)) (fault := false) : IO Unit := do
  let (r, views) ← IO.ofExcept (runHostObserved p name args)
  unless r.fault.isSome == fault && r.ok == result.isSome && r.word == result &&
      views.map ByteArray.data == (after.map List.toArray).toArray do
    throw (IO.userError s!"{name}: {repr r}; external bytes {views.map ByteArray.data}")

private def convert (p : Checked) (input before after : List UInt8) (result : Option UInt64) (fault := false) :=
  verify p "convert" [.bytes (bytes input), .mutbytes (bytes before)] result [input, after] fault

def main (args : List String) : IO Unit := do
  let [source, familySource] := args | throw (IO.userError "give the byte-map and layout-family fixture paths")
  let p ← IO.ofExcept (check (← readProgram source))
  convert p [0,1,0,4] [9,9,9] [2,5,9] (some 2)
  convert p [0,1,0,13] [9,9,9] [2,9,9] none
  convert p [0,1,0,14] [9,9,9] [2,9,9] none true
  convert p [0,1,1,0] [9,9,9] [2,9,9] none
  convert p [0] [9,9] [9,9] none
  convert p [0,1,0,4] [9] [9] none
  convert p [] [] [] (some 0)
  let inplace := fun before after result fault => verify p "captured_inplace"
    [.mutbytes (bytes before), .word 2] result [after] fault
  inplace [0,0,1,0,0,4] [0,0,3,0,0,6] (some 6) false
  inplace [0,0,1,0,0,13] [0,0,3,0,0,13] none false
  inplace [0,0,1,0,0,14] [0,0,3,0,0,14] none true
  inplace [255,255,255] [255,255,255] none false
  inplace [0,0,1,9] [0,0,1,9] none false
  inplace [] [] (some 0) false
  verify p "captured_separate"
    [.bytes (bytes [1,0,0,4,0,0]), .mutbytes (bytes [9,9,9,9,9,9,9]), .word 2]
    (some 6) [[1,0,0,4,0,0], [0,0,3,0,0,6,9]]
  verify p "captured_separate"
    [.bytes (bytes [1,0,0,4,0,0]), .mutbytes (bytes [9,9,9]), .word 2]
    none [[1,0,0,4,0,0], [9,9,9]]
  verify p "share" [.mutbytes (bytes [3,4])] (some 7) [[7,4]]
  verify p "share" [.mutbytes (bytes [250,7])] none [[250,7]]
  IO.println "reference: 15 map cases and 2 read-only reborrow cases passed"
  let family ← IO.ofExcept (check (← readProgram familySource))
  let input := [1,2,17,255]
  for (name, expected) in [("reorder_l_l", [2,2,18,255]), ("reorder_l_b", [2,2,255,18]),
      ("reorder_b_l", [3,1,0,18]), ("reorder_b_b", [1,3,18,0])] do
    verify family name [.bytes (bytes input), .mutbytes (bytes [9,9,9,9,9])]
      (some 4) [input, expected ++ [9]]
  IO.println "reference: four independently selected byte-layout combinations passed"
