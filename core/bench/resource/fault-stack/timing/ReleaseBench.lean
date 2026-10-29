import Vive.Values.Reference.Primitive
open Vive.Values Vive.Values.Reference

private def value (kind : String) (n : Nat) : Value := Id.run do
  let items := (List.range n).map fun i =>
    Value.record [.owner i #[i.toUInt64], .opaque "Handle" i]
  if kind == "record" then return .record items
  if kind == "buffer" then return .buffer n items.toArray
  if kind == "compact" then
    let k := n / 2
    return .compact (n + 7) ⟨(items.take k).toArray, 7, items.drop k⟩
  return .indexed n (items.flatMap (fun item => [none,some item])).toArray

@[noinline] private def runOne (v : Value) (salt : Nat) : Nat :=
  let m := release v { held := salt + 1000000 }
  m.held + m.released.size + m.hostReleased.size + m.released[0]?.getD 0

def main (args : List String) : IO Unit := do
  let [kind,n,reps] := args | throw <| IO.userError "shape n repetitions"
  let n := n.toNat!; let reps := reps.toNat!
  let val := value kind n
  let warm := runOne val 0
  let mut sum := 0
  let start ← IO.monoNanosNow
  for i in [:reps] do sum := sum + runOne val i
  let stop ← IO.monoNanosNow
  unless sum == warm * reps + (reps * (reps-1)) / 2 do throw <| IO.userError s!"bad result {sum}"
  IO.println s!"{stop-start} {sum}"
