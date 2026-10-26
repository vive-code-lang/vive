import Vive.Values.Syntax

open Vive.Values

def main (args : List String) : IO Unit := do
  for path in args do
    let p ← readProgram (System.FilePath.mk path)
    for r in p.records do
      IO.println s!"record {r.name} {r.isResource} {repr (r.fields.map (fun f => (f.name, f.ty)))}"
    for d in p.procs do
      if !d.isPrivate || d.foreignSymbol.isSome then
        IO.println s!"proc {d.name} {d.isPrivate} {repr d.foreignSymbol} {repr (d.args.map (fun a => (a.name, a.ty, a.live)))} {repr d.yes} {repr d.no}"
