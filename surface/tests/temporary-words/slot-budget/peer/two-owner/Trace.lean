import Vive.Values.Syntax
import Vive.Values.Run

open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine

private def entered (names : List (String × String)) (f : Frame) : Result (Option String) := do
  if f.pc != 0 then return none
  let some name := names.lookup f.proc.decl.location | return none
  let v ← liveAt f.slots 0
  let tag ← match v with
    | .word w => pure w
    | .record [.word w] => pure w
    | .record [.record [.word w]] => pure w
    | _ => throw "unexpected provider input"
  return some s!"{name}{tag}"

private def observe (p : Checked) (names : List (String × String)) (fuel : Nat)
    (f : Frame) (stack : List Continuation) (mem : Memory) (events : List String) : Result String := do
  match fuel with
  | 0 => throw "insufficient trace fuel"
  | n+1 =>
    let events := (← entered names f).elim events (fun e => events ++ [e])
    match ← advance p {} f stack mem with
    | .stop (.fault why) _ => throw why
    | .stop (.returned ok slots) m =>
      let tag ← if ok then readArg slots (.reg 3) else pure 111
      let value ← if ok then readArg slots (.reg 4) else pure 222
      return s!"{if ok then 1 else 0} {tag} {value} {m.held} {String.intercalate "," events}"
    | .next next stack' mem' => observe p names n next stack' mem' events

def main (args : List String) : IO Unit := do
  let [source] := args | throw <| IO.userError "expected Core source"
  let original ← IO.ofExcept <| check (← readProgram source)
  let entry := "surface_export"
  let p ← IO.ofExcept <| lowerKeys original entry
  let root ← IO.ofExcept <| findProc p entry
  let names ← IO.ofExcept <| ([("acquire","A"),("shift","S"),("close_it","C"),("close_held","T")] :
    List (String × String)).mapM fun (name, short) => do
    let fn ← findProc original name
    return (fn.decl.location, short)
  let stdin ← IO.getStdin
  repeat
    let s ← stdin.getLine
    if s.isEmpty then break
    let [x,y,mode] := s.trim.splitOn " " | throw <| IO.userError "expected x y mode"
    let words : List UInt64 := [x.toNat!.toUInt64,y.toNat!.toUInt64,mode.toNat!.toUInt64]
    let slots := (words.map fun w => some (.word w : Value)).toArray ++ #[none,none]
    IO.println (← IO.ofExcept (observe p names 10000 (frame root slots) [] {} []))
