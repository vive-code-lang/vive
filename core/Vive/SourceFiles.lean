import Vive.Frontend.Parser

namespace Vive

/-- Link each relative import once. Procedure names are shared across the
    program, and each procedure keeps its own file's builtin import scope. -/
private partial def load (path : System.FilePath) (seen : IO.Ref (List System.FilePath)) :
    IO Frontend.Document := do
  let path ← IO.FS.realPath path
  if (← seen.get).contains path then return {}
  seen.modify (path :: ·)
  let doc ← IO.ofExcept <| Frontend.parse (← IO.FS.readFile path) (some path.toString)
  let mut linked : Frontend.Document := { procs := doc.procs, frames := doc.frames }
  for dep in doc.dependencies do
    let next ← load ((path.parent.getD ".") / dep) seen
    linked := { linked with procs := linked.procs ++ next.procs, frames := linked.frames ++ next.frames }
  return linked

def readSource (path : System.FilePath) : IO Frontend.Document := do
  load path (← IO.mkRef [])

end Vive
