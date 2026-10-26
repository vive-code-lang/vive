import Vive.Frontend

namespace Vive

/-- Link each relative import once. Procedure names are shared across the
    program, and each procedure keeps its own file's builtin import scope. -/
private partial def load (path : System.FilePath) (seen : IO.Ref (List System.FilePath)) :
    IO (Array Frontend.Procedure) := do
  let path ← IO.FS.realPath path
  if (← seen.get).contains path then return #[]
  seen.modify (path :: ·)
  let doc ← IO.ofExcept <| Frontend.parse (← IO.FS.readFile path) (some path.toString)
  let mut procs := doc.procs
  for dep in doc.dependencies do
    procs := procs ++ (← load ((path.parent.getD ".") / dep) seen)
  return procs

def readSource (path : System.FilePath) : IO Frontend.Document := do
  return { procs := ← load path (← IO.mkRef []) }

end Vive
