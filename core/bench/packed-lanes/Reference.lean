import Vive.Values.Check
import Vive.Values.Reference.Host
import Vive.Values.Syntax
open Vive.Values

private def bytes (n seed : Nat) := ByteArray.mk <| (List.range n).toArray.map fun i => (57*i+83*(i%7)+seed).toUInt8

private def readSample (src : ByteArray) (w pos : Nat) (big : Bool) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [:w] do
    let atBit := 8*(if big then w-1-i else i)
    v := v ||| (src[pos+i]!.toUInt64 <<< atBit.toUInt64)
  return v

private def checkMap (p : Checked) (name : String) (w : Nat) (big : Bool) (n cap : Nat)
    (shift : UInt64) (deny : Bool) : IO Unit := do
  let tagged := name == "fallible" && 4 ≤ n
  let src := if tagged then ((bytes n 31).set! 2 0x34).set! 3 0x12 else bytes n 31
  let dst := bytes cap 77
  let count := n/w
  let mut ok := !deny && n%w == 0 && count ≤ cap
  let mut want := dst
  if ok then
    for i in [:count] do
      let v := readSample src w (i*w) big
      if name == "fallible" && v == 4660 then ok := false; break
      let sample := if name == "backwardsargs" then shift >>> (v%64) else v >>> (shift%64)
      want := want.set! i (sample &&& (if name == "othermask" then 254 else 255)).toUInt8
    if (name == "marked" || name == "refused") && count != 0 then want := want.set! 0 173
    if name == "refused" then ok := false
  let policy : RunPolicy := {denyAttempt := if deny then some 0 else none}
  let owned := name == "marked" || name == "refused"
  let expected := if ok then some ((count + (if name == "marked" then 17 else 0)).toUInt64) else none
  let (r,regions) ← IO.ofExcept <| runHostObserved p name [.bytes src,.mutbytes dst,.word shift] 100000 policy
  unless r.ok == ok && r.fault.isNone && r.word == expected && regions.map ByteArray.data == #[src.data,want.data] &&
      r.ownersCreated == (if owned && !deny then 1 else 0) && r.ownersReleased == (if owned && !deny then #[0] else #[]) do
    throw <| IO.userError s!"{name}/{n}/{cap}/{shift}/{deny} wanted {ok}/{expected}/{want.data}, got {repr r}/{regions.map ByteArray.data}"

private def checkRow (p : Checked) (n cap : Nat) (count step unit comp : UInt64) : IO Unit := do
  let pixels := bytes n 17
  let gray := bytes cap 91
  let mut want := gray
  let mut ok := [1,2,4].contains unit
  let mut pos := comp*unit
  let mut wpos := 0
  if ok then
    for _ in [:count.toNat] do
      if n < pos.toNat+unit.toNat || cap < wpos+unit.toNat then ok := false; break
      for j in [:unit.toNat] do want := want.set! (wpos+j) pixels[pos.toNat+j]!
      pos := pos+step
      wpos := wpos+unit.toNat
  let (r,regions) ← IO.ofExcept <| runHostObserved p "extract_packed" [.bytes pixels,.mutbytes gray,.word count,.word step,.word unit,.word comp]
  unless r.ok == ok && r.fault.isNone && regions.map ByteArray.data == #[pixels.data,want.data] do
    throw <| IO.userError s!"extract/{n}/{cap}/{count}/{step}/{unit}/{comp} wanted {ok}/{want.data}, got {repr r}/{regions.map ByteArray.data}"

def main (args : List String) : IO Unit := do
  let [maps,row] := args | throw <| IO.userError "expected selection and original row sources"
  let source ← IO.ofExcept <| check (← readProgram maps)
  let rowSource ← IO.ofExcept <| check (← readProgram row)
  let forms : List (String × Nat × Bool) := [("lane2le",2,false),("lane2be",2,true),("lane3le",3,false),("lane3be",3,true),("lane4le",4,false),("lane4be",4,true),("othermask",2,false),("backwardsargs",2,false),("fallible",2,false),("marked",3,true),("refused",4,false)]
  let mut maps := 0
  for (name,w,big) in forms do
    for n in [0,w-1,w,2*w,3*w,7*w] do
      for cap in [0,n/w-1,n/w,n/w+3] do
        for shift in ([0,7,8,15,16,23,24,31,32,63,64,65,72,0xffffffffffffffff] : List UInt64) do
          checkMap source name w big n cap shift false
          maps := maps+1
      if name == "marked" || name == "refused" then checkMap source name w big n (n/w+1) 8 true; maps := maps+1
  let mut rows := 0
  for n in [0,1,3,8,19,23,48] do
    for cap in [0,1,5,8,19] do
      for (count,step,unit,comp) in ([(0,4,1,0),(1,2,1,1),(5,3,1,1),(6,4,1,3),(6,4,1,8),(8,3,1,2),(4,0,1,0),(3,4,2,1),(3,8,4,1),(1,3,0,0),(2,4,8,1),(100,3,1,1),(2,3,1,0xffffffffffffffff),(3,0xffffffffffffffff,2,0)] : List (UInt64 × UInt64 × UInt64 × UInt64)) do
        checkRow rowSource n cap count step unit comp
        rows := rows+1
  IO.println s!"{maps} map/caller and ownership histories; {rows} original packed-row histories"
