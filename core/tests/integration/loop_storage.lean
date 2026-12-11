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

def LoopPlanCases.storage : IO Unit := do
  let root := "constant_churn"
  let graph ← IO.ofExcept <| lowerKeys (← Vive.Compiler.load "bench/hash-bound/churn.vive") root
  let (probe,site) ← lookup graph root
  check (site.linkedIndex && site.publications.get == .recognized) "private policy table lost its linked index"
  -- Replay the same proposal after changing the actual masked address
  -- or the refusal edge which guarded the decremented link.
  let escaped := probe.withCode (probe.code.map fun
    | .step (.bin .band d a b) x y => .step (.bin .bor d a b) x y
    | ins => ins)
  check (!Storage.Cursor.checked escaped site.toProbe false) "accepted a directory head outside the mask"
  let zero := probe.withCode (probe.code.map fun
    | .step (.cmp .eq a (.lit 0)) _ y => .step (.cmp .eq a (.lit 0)) y y
    | ins => ins)
  check (Storage.Cursor.checked zero site.toProbe false && !Storage.Cursor.checked zero site.toProbe true)
    "a masked directory read must not authorize a borrow after a zero link"
  check site.readAhead "a checked borrow could not supply the next directory link"
  -- Both addresses fit, but a new bucket head cannot use the previous
  -- cell's successor. Preserve the ordinary load in that case.
  let some head := probe.code.findSome? (fun ins => match ins with
    | .step (.bin .band d x y) .. => if d == site.predecessor then some (Op.bin .band d x y) else none
    | _ => none) | throw (IO.userError "missing directory head")
  let reseed := probe.withCode (probe.code.map fun
    | ins@(.step (.bin .add d _ _) x y) =>
      if d == site.predecessor then .step head x y else ins
    | ins => ins)
  check (Storage.Cursor.checked reseed site.toProbe true && !Storage.Cursor.carries reseed site.toProbe) "read a saved link after changing the cursor"
  let (_,openSite) ← lookup graph probe.decl.name
  check (openSite.publications.get != .recognized) "an external table inherited an internal constructor"
  for inserting in [true,false] do
    let (_,broken) ← lookup (← corrupt graph site.schema inserting) root
    check (broken.publications.get != .recognized) "a corrupted directory update was recognized as a paired link update"
  IO.println "Closed policy table, external table and two corrupted mutation paths distinguished"
