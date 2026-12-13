import Vive.Compiler.Load
import Vive.Compiler.Entries
import Vive.Core.KeyLower
import Vive.Core.Run

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

private def observed (names : List (String × String)) (f : Frame) : Result (Option String) := do
  if f.pc != 0 then return none
  let some name := names.lookup f.proc.decl.location | return none
  let first ← readArg f.slots (.reg 0)
  if name == "primary" then return some s!"primary:{first}"
  let second ← readArg f.slots (.reg 1)
  if name == "open" then
    return some s!"open:{first}:{if second == 0 then "refused" else "ok"}"
  let refused ← readArg f.slots (.reg 2)
  return some s!"release:{first}:{second}:{if refused == 0 then "ok" else "refused"}"

private def trace (p : Checked) (names : List (String × String)) (policy : RunPolicy)
    (fuel : Nat) (f : Frame) (stack : List Continuation) (mem : Memory)
    (events : List String) : Result String := do
  match fuel with
  | 0 => throw "scripted Reference trace exhausted its fuel"
  | remaining + 1 =>
    let events := match ← observed names f with | none => events | some event => events ++ [event]
    match ← advance p policy f stack mem with
    | .stop (.fault why) _ => throw why
    | .stop (.returned ok slots) final =>
      let tag ← if ok then readArg slots (.reg 5) else pure (18446744073709551615 : UInt64)
      let payload ← if ok then readArg slots (.reg 6) else pure (18446744073709551615 : UInt64)
      let text := if events.isEmpty then "-" else String.intercalate "," events
      return s!"{if ok then 1 else 0} {tag} {payload} {final.attempts} {final.held} {text}"
    | .next next rest memory => trace p names policy remaining next rest memory events

def main (args : List String) : IO Unit := do
  let [source, entry] := args
    | throw (IO.userError "expected source entry; rows on stdin: a b x y flow denied")
  let checked ← Vive.Compiler.load source
  let names ← IO.ofExcept ((["open", "release", "primary"] : List String).mapM fun name => do
    let key ← Vive.Compiler.Entries.select checked.procs "scripted provider" ("observe_" ++ name)
    let target ← findProc checked key
    return (target.decl.location, name))
  let p ← IO.ofExcept (lowerKeys checked entry)
  if p.procs.any (·.decl.foreignSymbol.isSome) then
    throw (IO.userError "scripted Reference twin unexpectedly contains a foreign leaf")
  let root ← IO.ofExcept (findProc p entry)
  let input ← IO.getStdin
  repeat
    let raw ← input.getLine
    if raw.isEmpty then break
    let line := raw.trim
    if line.isEmpty then continue
    let [a,b,x,y,flow,denied] := line.splitOn " "
      | throw (IO.userError "expected six space-separated inputs")
    let values ← [a,b,x,y,flow].mapM fun text =>
      match text.toNat? with
      | some n => pure (some (Value.word (UInt64.ofNat n)))
      | none => throw (IO.userError "expected an unsigned numeric input")
    let deny ← if denied == "none" then pure none else
      match denied.toNat? with
      | some n => pure (some n)
      | none => throw (IO.userError "expected none or an allocation ordinal")
    let slots : Slots := (values ++ [none,none]).toArray
    let row ← IO.ofExcept (trace p names {denyAttempt := deny} 20000 (frame root slots) [] {} [])
    IO.println row
