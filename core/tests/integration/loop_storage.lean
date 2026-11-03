import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Pipeline

open Vive.Core Vive.Core.Loops

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def lookup (g : Checked) (root : String) : IO (CheckedProc × Storage.Sites) := do
  let program ← IO.ofExcept (Optimizer.run g root)
  let [row] := program.procedures.filterMap (fun w => w.loops.storage.sites[0]?.map (w.proc,·)) |
    throw (IO.userError "expected a single directory traversal")
  return row

/-- Keep the procedure and the nominal type. Break only the edge update
that used to conserve live targets. -/
private def corrupt (graph : Checked) (schema : Storage.Schema) (insertion : Bool) : IO Checked := do
  let some proc := graph.procs.find? (fun p =>
    p.code.any (fun i => match i with
      | .step (.pack d _) .. => Storage.slotTy p d == some schema.record
      | _ => false) && p.code.any (fun i => match i with
        | .step (.sput ..) .. => insertion
        | .step (.stake ..) .. => !insertion
        | _ => false)) | throw (IO.userError "missing collection mutator")
  let some pc := proc.code.findIdx? (fun i => i matches .step (.store ..) ..) |
    throw (IO.userError "missing metadata update")
  let code := proc.code.modify pc fun i => match i with
    | .step (.store s ix _) yes no => .step (.store s ix (.lit 4097)) yes no
    | other => other
  let edited := proc.withCode code
  return {graph with procs := graph.procs.map fun q => if q.decl.name == proc.decl.name then edited else q}

def main : IO Unit := do
  let root := "constant_churn"
  let graph ← IO.ofExcept <| lowerKeys (← Vive.Compiler.load "bench/hash-bound/churn.vive") root
  let (probe,site) ← lookup graph root
  check site.liveLinks "private policy table lost its issued link proof"
  let (_,openSite) ← lookup graph probe.decl.name
  check (!openSite.liveLinks) "an external table inherited an internal constructor proof"
  for inserting in [true,false] do
    let (_,broken) ← lookup (← corrupt graph site.schema inserting) root
    check (!broken.liveLinks) "a corrupted directory update retained the occupied-cell proof"
  IO.println "Closed policy table, external table and two corrupted mutation paths distinguished"
