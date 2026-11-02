import Vive.Core.Check
import Vive.Frontend

open Vive.Core

/-- Programmatic clients can put a literal instruction in a procedure which
    already holds a reference to its index. The source table declaration cannot. -/
private def probe (dropFirst : Bool) : Result Checked := do
  let close := ["ref.word seen loan", "drop loan"]
  let lines := ["import storage", "proc probe in index:word ok = err =",
    "locals loan:ref<word> seen:word", "ref.local loan index"] ++
    (if dropFirst then close else []) ++ ["table.lookup index else miss"] ++
    (if dropFirst then [] else close) ++ ["return ok", "miss:"] ++
    (if dropFirst then [] else ["drop loan"]) ++ ["return err", "end"]
  let p := (← Vive.Frontend.fromFiles {texts := [("Programmatic.vive", String.intercalate "\n" lines)]}).program
  let attach (line : Line) : Line :=
    if line.words.head? == some "table.lookup" then
      { line with literalTable := some ⟨.u8, #[7]⟩ }
    else line
  check { p with procs := p.procs.map fun d => { d with body := d.body.map attach } }

def main : IO Unit := do
  discard <| IO.ofExcept (probe true)
  match probe false with
  | .ok _ => throw (IO.userError "lookup accepted an index with a live read loan")
  | .error e => unless e.endsWith "'index' has a live read span or reference" do
      throw (IO.userError e)
  IO.println "literal lookup rejects a live index loan and accepts the index after release"
