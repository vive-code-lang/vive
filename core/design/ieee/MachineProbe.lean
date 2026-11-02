import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def input (s : String) : Option HostInput := do
  if s.startsWith "b:" || s.startsWith "m:" then
    let raw := s.drop 2
    let bytes ← (if raw.isEmpty then [] else raw.splitOn ",").mapM fun x => do
      let n ← x.toNat?
      if n > 255 then none else some n.toUInt8
    let data := ByteArray.mk bytes.toArray
    return if s.startsWith "m:" then .mutbytes data else .bytes data
  return .word (← (← (wordLiteral? s).toOption))

private def render (bytes : ByteArray) :=
  String.intercalate "," (bytes.data.toList.map (fun b => toString b.toNat))

/-- Use the ordinary checked machine, including host refusal, byte regions and
    calls. One line contains an entry name followed by its host inputs. -/
def main (paths : List String) : IO Unit := do
  let [path] := paths | throw (IO.userError "expected one linked Vive program")
  let checked ← Vive.Compiler.load path
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let name :: args := (line.trim.splitOn " ").filter (!·.isEmpty) | throw (IO.userError "missing entry")
    let some xs := args.mapM input | throw (IO.userError "invalid word or byte view")
    let (report,regions) ← IO.ofExcept <| runHostObserved checked name xs
    let status := if let some _ := report.fault then "fault" else if report.ok then
      String.intercalate " " (report.outputs.map fun (_,w) => toString w)
      else "refused"
    stdout.putStrLn (String.intercalate "|" (status :: regions.toList.map render))
