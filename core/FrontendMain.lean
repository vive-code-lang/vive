import Vive.SourceFiles
import Vive.StandardFrontend

open Vive

private def choose : Language.Machine System.State Nat → List Bool
  | .calling _ _ _ _ _ child => choose child
  | .joining _ _ _ _ (.returned _ _) right => false :: choose right
  | .joining _ _ _ _ left _ => true :: choose left
  | _ => []

private def words (state : System.State) : String := Id.run do
  let vals := state.zipIdx.filterMap fun (r, i) => match r.val with
    | .word v => some s!"slot {i} = {v}" | _ => none
  return if vals.isEmpty then "" else ", " ++ String.intercalate ", " vals

private def run (image : Language.Image System.Op Nat) (allocate branch : Bool) :
    Nat → Nat → Language.Machine System.State Nat → Except String String
  | _, steps, .returned ok state => .ok <|
    s!"returned {if ok then "ok" else "err"} after {steps} steps; " ++
    s!"{state.foldl (fun n row => n + row.receipts.length) 0} release receipts{words state}"
  | 0, steps, _ => .error s!"execution has not returned after {steps} steps"
  | fuel + 1, steps, machine => do
    let turn : Language.Turn Bool := ⟨choose machine, branch, allocate⟩
    let some (next, _) := Language.step System.runtime image turn machine ()
      | throw "runtime fault"
    run image allocate branch fuel (steps + 1) next

private def runMain (p : Frontend.Checked) (allocate branch : Bool) : Except String String := do
  let exe ← Frontend.checkExecutable p
  run p.image allocate branch 100000 0 (.active exe.mainId 0 (System.initial exe.decl.entry.length))

private def perform [DecidableEq T] (cmd : String) (doc : Frontend.Document)
    (d : Frontend.Dialect T Op Cut)
    (boundary : Frontend.Compiled d.rules → Frontend.Result Unit)
    (interpret : Frontend.Compiled d.rules → Frontend.Result String) : Frontend.Result String := do
  let program ← Frontend.compileWith d doc
  match cmd with
  | "check" => return s!"checked {program.core.length} procedures"
  | "check-exe" => boundary program; return "checked executable entry and exits"
  | _ => interpret program

private def execute (source cmd : String) (cfg : StandardFrontend.RunOptions) : Frontend.Result String := do
  let doc ← Frontend.parse source
  if doc.language != "standard" && (cfg.cancel || !cfg.ack) then
    throw "--cancel and --lost-ack require language standard"
  match doc.language with
  | "system" =>
    perform cmd doc Frontend.systemDialect
      (fun p => (Frontend.checkExecutable p).map (fun _ => ())) (runMain · cfg.allocate cfg.branch)
  | "channel" =>
    perform cmd doc LinkFrontend.dialect
      (fun p => (LinkFrontend.checkExecutable p).map (fun _ => ())) (LinkFrontend.runMain · cfg.allocate cfg.branch)
  | "standard" =>
    perform cmd doc StandardFrontend.dialect
      (fun p => (StandardFrontend.checkExecutable p).map (fun _ => ())) (StandardFrontend.runMain · cfg)
  | other => throw s!"unknown language '{other}'"

private def command (cmd path : String) (cfg : StandardFrontend.RunOptions := {}) : IO UInt32 := do
  match execute (← Vive.readSource path) cmd cfg with
  | .error err => IO.eprintln s!"{path}: {err}"; return 1
  | .ok result => IO.println result; return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] => command "check" path
  | ["check-exe", path] => command "check-exe" path
  | "run" :: path :: flags =>
    let options := ["--branch-false", "--allocation-fails", "--cancel", "--lost-ack"]
    if flags.all options.contains then
      command "run" path {
        allocate := !flags.contains "--allocation-fails"
        branch := !flags.contains "--branch-false"
        cancel := flags.contains "--cancel"
        ack := !flags.contains "--lost-ack" }
    else
      IO.eprintln s!"unknown run option; available options are {String.intercalate ", " options}"
      return 2
  | _ =>
    IO.eprintln "usage: vive check FILE | vive check-exe FILE | vive run FILE [--branch-false] [--allocation-fails] [--cancel] [--lost-ack]"
    return 2
