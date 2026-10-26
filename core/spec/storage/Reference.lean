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
  let [source] := args | throw (IO.userError "give the byte-map fixture path")
  let p ← IO.ofExcept (check (← readProgram source))
  convert p [0,1,0,4] [9,9,9] [2,5,9] (some 2)
  convert p [0,1,0,13] [9,9,9] [2,9,9] none
  convert p [0,1,0,14] [9,9,9] [2,9,9] none true
  convert p [0,1,1,0] [9,9,9] [2,9,9] none
  convert p [0] [9,9] [9,9] none
  convert p [0,1,0,4] [9] [9] none
  convert p [] [] [] (some 0)
  verify p "share" [.mutbytes (bytes [3,4])] (some 7) [[7,4]]
  verify p "share" [.mutbytes (bytes [250,7])] none [[250,7]]
  IO.println "reference: 7 map cases and 2 read-only reborrow cases passed"
