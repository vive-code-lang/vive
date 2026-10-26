import Vive.Values.Run

open Vive.Values

private def observe (words : Subarray UInt64) (middle : Bool) : UInt64 := Id.run do
  let mut values : Array UInt64 := #[11,22,33,44]
  let mut status : UInt64 := 0
  for (index,j) in ([2,0,4,6] : List Nat).zipIdx do
    if middle && j == 0 then continue
    let some w := words[index]? | status := UInt64.ofNat (9+j); break
    values := values.set! j w
  return values.foldl (fun d w => 257*d+w) status

def main (args : List String) : IO Unit := do
  let source := args.head?.getD "bench/optimizer/fixed-loads/reads.vive"
  let p ← IO.ofExcept (check (← readProgram source))
  let data := ((List.range 24).map fun i => (0xffffffffffffffff : UInt64) - UInt64.ofNat (31*(24-i))).toArray
  let mut calls := 0
  for n in [:22] do
    let words := data.toSubarray (24-n) 24
    for mode in [0,1] do
      let (r, _) ← IO.ofExcept (runHostObserved p "observe" [.span words,.word mode])
      unless r.word == some (observe words (mode == 1)) do throw (IO.userError s!"observe: {repr r}")
      calls := calls+1
      let (pick, _) ← IO.ofExcept (runHostObserved p "picked" [.span words,.word mode])
      let first := if mode == 1 then 7 else 3
      let value := if n > 9 then words[9]!+100 else if n > first then words[n-1]! else 29
      unless pick.word == some value && pick.fault.isNone do throw (IO.userError s!"picked: {repr pick}")
      calls := calls+1
    let (extreme, _) ← IO.ofExcept (runHostObserved p "extreme" [.span words])
    unless extreme.word == some ((words[0]?.getD 31)+41) do throw (IO.userError "maximum index")
    calls := calls+1
    for k in [:n+1] do
      let right := data.toSubarray (24-n) (24-n+k)
      let (r, _) ← IO.ofExcept (runHostObserved p "extents" [.span words,.span right])
      let want := if k < 3 then none else some (words[0]! + words[1]! + words[2]!)
      unless r.word == want && r.fault.isNone do throw (IO.userError s!"extents: {repr r}")
      calls := calls+1
    for deny in ([none,some 0,some 1] : List (Option Nat)) do
      let (r, _) ← IO.ofExcept (runHostObserved p "nested" [.span words] 1000 {denyAttempt := deny})
      let want := if deny.isNone && n ≥ 3 then some (words[0]!+words[1]!+words[2]!) else none
      let created := deny.getD 2
      unless r.word == want && r.fault.isSome == (deny.isNone && n == 1) &&
          r.allocationsAttempted == (if deny == some 0 then 1 else 2) && r.ownersCreated == created &&
          r.ownersReleased == (List.range created).reverse.toArray && r.elementsHeld == 0 do
        throw (IO.userError s!"nested: n={n} deny={deny} {repr r}")
      calls := calls+1
    let r ← IO.ofExcept (runWordsObserved p "owned" [UInt64.ofNat n])
    unless r.word == (if n ≥ 3 then some 0 else none) && r.fault.isNone &&
        r.ownersCreated == r.ownersReleased.size && r.elementsHeld == 0 do
      throw (IO.userError s!"owned: {repr r}")
    calls := calls+1
    let picked ← IO.ofExcept (runWordsObserved p "borrowed" [UInt64.ofNat n])
    let value := if n > 3 then 100 else if n > 1 then 0 else 29
    unless picked.word == some value && picked.fault.isNone && picked.ownersCreated == picked.ownersReleased.size &&
        picked.elementsHeld == 0 do throw (IO.userError s!"borrowed: {repr picked}")
    calls := calls+1
  if let some longSource := (args[1]? : Option String) then
    let long ← IO.ofExcept (check (← readProgram longSource))
    let values := ((List.range 80).map fun i => (0xffffffffffffffff : UInt64) - UInt64.ofNat (31*(80-i))).toArray
    for n in [:72] do
      let words := values.toSubarray (80-n) 80
      for (first,mode) in ([2,17,18,64,65,66,67,68] : List Nat).zipIdx do
        let (r, _) ← IO.ofExcept (runHostObserved long "long_pick" [.span words,.word (UInt64.ofNat mode)])
        let want := if n > 68 then words[68]!+131 else if n > first then words[n-1]! else 45
        unless r.word == some want && r.fault.isNone do throw (IO.userError s!"long_pick: {repr r}")
        calls := calls+1
  IO.println s!"{calls} interpreter calls agree on words, faults and owner release order."
