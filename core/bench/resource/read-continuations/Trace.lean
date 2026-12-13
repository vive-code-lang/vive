import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Frontend
import Vive.Core.Run

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

private def residentWord : Value → Result UInt64
  | .buffer 1 xs => match xs.toList with
    | [.word n] => pure n
    | _ => throw "unexpected resident elements"
  | _ => throw "expected a one-word buffer"

private def describe : Value → Result String
  | .slice _ first stop => pure s!"slice({first},{stop})"
  | b@(.buffer ..) => do return s!"buffer({← residentWord b})"
  | .record [.record [.word generation], buffer] => do return s!"read({generation},{← residentWord buffer})"
  | .record [.record [.word generation]] => pure s!"phase({generation})"
  | .record [.word generation] => pure s!"receipt({generation})"
  | _ => throw "unexpected continuation input"

/-- Record the callee's actual live slots on entry, before it samples or
    discharges any role. The checker supplies their source names and types. -/
private def inputs (name : String) (f : Frame) : Result String := do
  let mut fields := []
  for (s,i) in f.proc.decl.slots.zipIdx do
    if let some v := f.slots[i]?.join then
      fields := fields ++ [s!"{s.name}={← describe v}"]
  return String.intercalate " " (name :: fields)

private def trace (p : Checked) (client : String) (handlers : List (String × String))
    (policy : RunPolicy) (fuel : Nat) (f : Frame)
    (stack : List Continuation) (mem : Memory) (edge : Option String) : Result String := do
  match fuel with
  | 0 => throw "trace ran out of fuel"
  | remaining + 1 =>
    match ← advance p policy f stack mem with
    | .stop (.fault why) _ => throw why
    | .stop (.returned ok slots) final =>
      let words ← if ok then [3,4,5,6].mapM (fun i => readArg slots (.reg i)) else pure []
      return String.intercalate "\t" [edge.getD "-",toString ok,
        String.intercalate " " (words.map toString),toString final.attempts,toString final.held]
    | .next next rest m =>
      let selected := if f.proc.decl.location == client then handlers.lookup next.proc.decl.location else none
      if let some name := selected then
        let observation ← inputs name next
        let history := match edge with
          | none => observation
          | some prior => prior ++ "; " ++ observation
        trace p client handlers policy remaining next rest m (some history)
      else trace p client handlers policy remaining next rest m edge

def main : List String → IO Unit
  | [source] => do
    let path ← IO.FS.realPath source
    let files ← Vive.Source.load path
    let checked ← Vive.Compiler.checkFiles files
    let client ← IO.ofExcept (findProc checked ((files.names.getD path.toString {}).symbol "finish_read"))
    let names := files.names.getD client.decl.origin {}
    let handlers ← IO.ofExcept (["on_pending","on_late","on_ready","on_retired"].mapM fun name => do
      let target ← findProc checked (names.symbol name)
      return (target.decl.location,name))
    let p ← IO.ofExcept (lowerKeys checked "probe")
    let root ← IO.ofExcept (findProc p "probe")
    for gen in ([0,9,4294967296,18446744073709551614,18446744073709551615] : List UInt64) do
      for target in [gen,gen+1] do
        for ack in [gen,gen+1] do
          for denied in [false,true] do
            let policy : RunPolicy := {denyAttempt := if denied then some 0 else none}
            let args : Slots := #[some (.word gen),some (.word target),some (.word ack),none,none,none,none]
            let row ← IO.ofExcept (trace p client.decl.location handlers policy 1000 (frame root args) [] {} none)
            IO.println s!"{gen}\t{target}\t{ack}\t{if denied then 1 else 0}\t{row}"
  | _ => throw (IO.userError "expected the Core entry source")
