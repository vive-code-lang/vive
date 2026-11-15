import Vive.Core.Tabulate

namespace Vive.Core

/-- Stream table images in declaration and row order. The caller supplies a
    provisional sink so a refusal at a later row publishes no prefix. -/
def writeTableRows (p : Checked) (output : IO.FS.Handle) : IO Unit := do
  let mut first := true
  for proc in p.procs do
    let decl := proc.decl
    if decl.isPrivate then continue
    let product : WordWidth × Nat × (Nat → Result UInt64) ← match decl.body[0]?.bind (·.literalTable), decl.tabulate with
      | some table,_ => pure (table.width,table.words.size,fun (i : Nat) => (Except.ok table.words[i]! : Result UInt64))
      | none,some spec => do
        let row ← IO.ofExcept (tabulateRow p decl.name spec.count spec.width.bits)
        pure (spec.width,spec.count,row)
      | none,none => continue
    let (width,count,row) := product
    unless first do output.putStr "\n"
    first := false
    output.putStr (decl.name ++ "\t" ++ toString width.bits)
    for i in [:count] do
      let word ← IO.ofExcept (row i)
      output.putStr ("\t" ++ toString word)

end Vive.Core
