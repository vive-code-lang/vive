import Vive.Core.Tabulate

namespace Vive.Core

private partial def columns (path : String) : IntegralShape → List (String × IntRep)
  | .scalar rep => [(path,rep)]
  | .product r fields =>
    (r.fields.zip fields).flatMap fun (field,s) => columns (path ++ "." ++ field.name) s
  | .array size elem => (List.range size).flatMap fun i => columns (path ++ "[" ++ toString i ++ "]") elem

private abbrev Column := String × WordWidth × Nat × (Nat → Result UInt64)

private def tableColumns (p : Checked) (decl : Proc) : Result (List Column) := do
  if let some table := decl.body[0]?.bind (·.literalTable) then
    return [(decl.name,table.width,table.words.size,fun i => .ok table.words[i]!)]
  let some spec := decl.tabulate | return []
  if let some width := spec.width then
    let row ← tabulateRow p decl.name spec.count width.bits
    return [(decl.name,width,spec.count,row)]
  let some shape := IntegralShape.ofType? p.records decl.args[1]!.ty | throw "expected integral table result"
  let fields := columns decl.name shape
  let words ← tabulateWords p decl.name spec.count 64
  let stride := fields.length
  return fields.zipIdx.map fun ((name,rep),j) =>
    (name, rep.width, spec.count, fun i => .ok words[i * stride + j]!)

/-- Stream table images in declaration and row order. The caller supplies a
    provisional sink so a refusal at a later row publishes no prefix. -/
def writeTableRows (p : Checked) (output : IO.FS.Handle) : IO Unit := do
  let mut first := true
  for proc in p.procs do
    let decl := proc.decl
    if decl.isPrivate then continue
    for (name,width,count,row) in (← IO.ofExcept (tableColumns p decl)) do
      unless first do output.putStr "\n"
      first := false
      output.putStr (name ++ "\t" ++ toString width.bits)
      for i in [:count] do
        let word ← IO.ofExcept (row i)
        output.putStr ("\t" ++ toString word)

end Vive.Core
