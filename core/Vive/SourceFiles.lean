import Lean

namespace Vive

/-- Link each relative import once. Procedure names share the same namespace,
    and the usual parser and checker see the entire linked program. -/
private partial def load (path : System.FilePath) (seen : IO.Ref (List System.FilePath)) : IO String := do
  let path ← IO.FS.realPath path
  if (← seen.get).contains path then return ""
  seen.modify (path :: ·)
  let mut body := #[]
  let mut dependencies := #[]
  let mut inHeader := true
  for line in (← IO.FS.readFile path).splitOn "\n" do
    let words := ((line.splitOn "#").head!.split Char.isWhitespace).filter (· != "")
    match words with
    | ["import", name] =>
      unless inHeader do throw (IO.userError s!"{path}: imports must precede procedures")
      dependencies := dependencies.push ((path.parent.getD ".") / name)
      body := body.push ""
    | _ =>
      if words.head? == some "proc" then inHeader := false
      body := body.push line
  for dep in dependencies do
    body := body.push (← load dep seen)
  return String.intercalate "\n" body.toList

def readSource (path : System.FilePath) : IO String := do
  load path (← IO.mkRef [])

end Vive
