import Vive.Values.Tabulate

namespace Vive.Values.CLI

/-- Publish the same checked words consumed by native code, including computed tables. -/
def tableRows (p : Checked) : Result String := do
  let mut entries := []
  for proc in p.procs do
    let decl := proc.decl
    unless decl.isPrivate do
      let image ← match decl.body[0]?.bind (·.literalTable), decl.tabulate with
        | some table, _ => pure (some (table.width, table.words))
        | none, some spec => do
          let words ← tabulateWords p decl.name spec.count spec.width.bits
          pure (some (spec.width, words))
        | none, none => pure none
      if let some (width, words) := image then
        let fields := decl.name :: toString width.bits :: words.toList.map toString
        entries := "\t".intercalate fields :: entries
  return "\n".intercalate entries.reverse

end Vive.Values.CLI
