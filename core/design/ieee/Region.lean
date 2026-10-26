import Native
import Outcomes

open Vive.IEEE.Scalar

/-- Read a checked unit from the supplied source files. In run mode, stdin
    contains a procedure name and raw unsigned words, one invocation per line. -/
def main : List String → IO Unit
  | mode :: paths => do
    if paths.isEmpty then throw (IO.userError "provide at least one source file")
    let sources ← paths.mapM fun (path : String) => do return (path, ← IO.FS.readFile path)
    let procs ← IO.ofExcept <| elaborate sources
    let out ← IO.getStdout
    match mode with
    | "emit" => out.putStr (emit procs)
    | "check" => for proc in procs do out.putStrLn proc.name
    | "run" =>
      let input ← IO.getStdin
      repeat
        let ln ← input.getLine
        if ln.isEmpty then break
        let name :: xs := (ln.trim.splitOn " ").filter (!·.isEmpty) | throw (IO.userError "missing procedure")
        let some proc := procs.find? (·.name == name) | throw (IO.userError s!"unknown procedure '{name}'")
        let args ← xs.mapM fun x => do
          let some word ← IO.ofExcept (Vive.Values.wordLiteral? x) | throw (IO.userError "expected word")
          return word
        unless args.length == proc.inputs.length do throw (IO.userError s!"wrong host arity for '{name}'")
        out.putStrLn (match proc.run args with | some n => toString n | none => "refused")
    | _ => throw (IO.userError "expected check, run or emit")
  | _ => throw (IO.userError "expected a mode and source files")
