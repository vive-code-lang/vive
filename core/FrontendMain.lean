import Vive.Compiler.Reference
import Vive.Compiler.Opt.Command
import Vive.Compiler.Coverage
import Vive.Core.SSA.Print
import Vive.Core.HostOwned

open Vive

def main (args : List String) : IO UInt32 := do
  if let "package" :: rest := args then
    let driver := (← IO.appDir) / "../../.." / "tools/packages/build.py"
    let child ← IO.Process.spawn {cmd := "python3", args := #[driver.toString] ++ rest.toArray}
    return ← child.wait
  if let "opt" :: rest := args then return ← Compiler.Opt.run rest
  let usage := "usage: " ++ String.intercalate "\n       "
    ["vive (check | check-exe | run | ssa) FILE [flags or procedure]",
     Compiler.Inspect.usage, Compiler.Coverage.usage, Compiler.LoopReport.usage,
     "vive package (check|build|pack|interface|contract|lock) MANIFEST", Compiler.Opt.usage]
  let cmd :: path :: flags := args | IO.eprintln usage; return 2
  if cmd == "loops" then
    let root :: options := flags | IO.eprintln usage; return 2
    let some r := Compiler.LoopReport.parse {root} options | IO.eprintln usage; return 2
    return ← Compiler.LoopReport.run path r
  let (flags,metadata) := match cmd,flags.reverse with
    | "coverage", file :: "--host-types" :: rest => (rest.reverse,some file)
    | _,_ => (flags,none)
  unless cmd == "run" || (cmd == "ssa" && flags.length == 1) || ((cmd == "check" || cmd == "check-exe") && flags.isEmpty) ||
      (cmd == "coverage" && (flags.length ≤ 1 || flags matches [_, "--waits"])) ||
      (cmd == "inspect" && flags.length ≥ 2 && (Compiler.Inspect.trials? (flags.drop 2)).isSome) do
    IO.eprintln usage; return 2
  try
    let files ← Source.load path
    let grants ← metadata.mapM fun path => IO.FS.readFile path
    let program ← IO.ofExcept (Compiler.fromFiles files (grants.elim pure Core.HostOwned.bindMetadata))
    let result : Frontend.Result String := do
      match cmd with
      | "check" => pure s!"checked {program.procs.length} procedures"
      | "coverage" =>
        if flags == ["--typing"] then return (Compiler.Coverage.declaredTyping program).compress
        if let [name,"--waits"] := flags then return (← Compiler.Coverage.waits program name).compress
        let file := files.texts.head!.1
        let evidence := Compiler.Coverage.Evidence.standalone (some files)
        if flags == ["--entries"] then return (← Compiler.Coverage.inventory program (·.decl.origin == file) evidence).compress
        return (← Compiler.Coverage.report program flags.head? (some file) evidence).compress
      | "inspect" =>
        let trials := (Compiler.Inspect.trials? (flags.drop 2)).get!
        return (← Compiler.Inspect.atSite files program flags[0]! flags[1]! trials).compress
      | "ssa" =>
        let p ← program.entry flags.head!
        return p.graph.format p.decl
      | "check-exe" => Compiler.checkExecutable program; return "checked executable entry and exits"
      | _ => Compiler.reference program flags
    IO.println (← IO.ofExcept result)
    return 0
  catch err => IO.eprintln (toString err); return 1
