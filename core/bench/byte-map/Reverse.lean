import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def bytes (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

private def expect (p : Checked) (name : String) (source result : List UInt8)
    (arguments : List UInt64) (size : Option UInt64) (fault := false) (owners := 0) : IO Unit := do
  let initial := bytes (List.replicate result.length 231)
  let input := bytes source
  let (r, views) ← IO.ofExcept <| runHostObserved p name
    ([.bytes input, .mutbytes initial] ++ arguments.map HostInput.word)
  unless r.word == size && r.ok == size.isSome && r.fault.isSome == fault &&
      r.ownersCreated == owners && r.ownersReleased.size == owners &&
      views.map ByteArray.data == #[input.data, result.toArray] do
    throw (IO.userError s!"{name}: {repr r}, {views.map ByteArray.data}")

def main : IO Unit := do
  let p ← Vive.Compiler.load "bench/byte-map/reverse.vive"
  expect p "alternate" [0,1,2,3,4] [5,2,3,0,1,231] [] (some 5)
  expect p "wider" [7,32,123] [0,123,0,32,0,7,231] [] (some 6)
  expect p "wider" [7,32,123] [231,231,231,231,231] [] none
  expect p "wider" [] [231] [] (some 0)
  expect p "narrow" [0,0,4,0,0,7,0,1,0,0,0,19] [19,231,231,231] [] none
  expect p "narrow" [0,0,8,0] [231,231] [] none
  expect p "ordered" [1,2,7,8] [11,4,1,2,231] [3] (some 4)
  expect p "ordered" [17,13,2,7] [4,1,231,231] [3] none
  expect p "ordered" [13,17,2,7] [4,1,231,231] [3] none true 1
  expect p "nested" [9,1,2,3,4,5,99] [231,231,231,231,4,3,2,231] [3] (some 3)
  expect p "nested" [9,1,2,3,4,5,99] [231,231,231,231,231,231,231,231] [4] none
  expect p "nested" [9,1,2,3,4,5,99] [231,231,231,231,231,231,231,231] [0] (some 0)
  IO.println "reverse map: widening, narrowing, ordered refusal/fault effects and nested windows passed"
