import Vive.Values.Check
import Vive.Values.Syntax

open Vive.Values

/-- A raw caller can supply labels that look like disjoint windows with
    actually overlapping runtime coordinates. The ordinary program checker
    discards those labels before it considers the write. -/
def main : IO Unit := do
  let source := "import storage\nproc raw in data:buffer<word> a:word n:word b:word m:word ok = err =\n  locals view:slice<word>\n  slice.open view data a n ?\n  buffer.reverse_range data b m else close\n  drop view\n  return ok\nclose:\n  drop view\n  return err\nend\n"
  let program ← IO.ofExcept (parseProgram [("raw.vive", source)])
  for windows in [[], [⟨1,2⟩, ⟨3,4⟩]] do
    let claimed := {program with procs := program.procs.map fun d => {d with childWindows := windows}}
    match check claimed with
    | .ok _ => throw (IO.userError "raw annotated access was admitted")
    | .error e =>
      unless e.endsWith "'data' has a live read span or reference" do throw (IO.userError e)
  IO.println "The same raw whole-buffer write is refused with and without forged child bounds."
