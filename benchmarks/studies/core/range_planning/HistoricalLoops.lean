-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Compiler.Load
import Vive.Core.Native
import Vive.Core.Rust

/-! Observe the pre-cutover planner at revision 794e55638. The exported bytes
    come from the normal callable C or safe Rust entry. Candidate rows identify
    the stage that produced them, including plans discovered inside rendering. -/
open Lean Vive.Core

private def site (family : String) (pc : Nat) (pcs : List Nat := []) (guard := "") : Json :=
  Json.mkObj [("family",toJson family), ("pc",toJson pc), ("sites",toJson pcs), ("guard",toJson guard)]

private def accesses (worker : Optimizer.Procedure) : List Json :=
  worker.proc.code.toList.zipIdx.filterMap fun (instr,pc) => do
    let access ← Optimizer.Access.atInstr instr
    return Json.mkObj [("pc",toJson pc), ("width",toJson access.width), ("view",toJson access.owner),
      ("ordinary",toJson (worker.inBounds pc)), ("guarded",toJson (worker.inBounds pc .guarded)),
      ("full",toJson (worker.inBounds pc .full))]

private def cSites (e : Native.Emitter) : List Json := Id.run do
  let mut rows := []
  if let some plan := e.patterns.identity then rows := site "identity-map" plan.head :: rows
  if let some plan := e.patterns.packed then rows := site "packed-map" plan.head :: rows
  if let some plan := e.countedMap then
    rows := site "counted-map" plan.head [plan.call.pc] (if plan.guardCapture then "capture" else "") :: rows
  if let some plan := e.version then
    rows := site "bounds-version" plan.header (List.range' plan.region.first plan.region.size)
      (match plan.guard with | .iteration _ => "iteration" | .entry _ => "entry") :: rows
  for l in e.counted do rows := site "counted-access" l.head (l.fields.map (·.pc)) :: rows
  for l in e.structuredLoops do rows := site "structured" l.head (List.range' l.head (l.finish-l.head)) :: rows
  for l in e.strips do rows := site "strip" l.header (List.range' l.header (l.finish-l.header)) :: rows
  for l in e.boundedCopies do rows := site "bounded-copy" l.head [l.loop.postTest] :: rows
  if let some l := e.finiteRow then rows := site "finite-fma" l.head [l.back] "finite worker" :: rows
  let words := e.recordWords
  if e.recordFields.isEmpty then
    for (pc,l) in (Optimizer.FrameOutputs.mk words (fun _ => words)).records e.proc do
      rows := site "record-validation" pc [l.back] :: rows
  let table := PreparedTables.empty.words e.graph
  for l in LinearByteFold.plans e.graph (LinearByteFold.reader e.graph table) (fun _ => none) e.proc
      ((e.proc.reachable).toOption.getD []) do rows := site "linear-byte-fold" l.head :: rows
  for pc in [:e.proc.code.size] do
    if (e.patterns.fills.get? pc).isSome then rows := site "indexed-fill" pc :: rows
    if let some l := e.patterns.loops.get? pc then rows := site (match l with
      | .repeatStore _ => "repeat-store" | .countShifts _ => "count-shifts" | .moveBytes _ => "move-bytes") pc :: rows
    if let some l := e.patterns.byteRuns[pc]? then rows := site "byte-predicate-run" pc [l.latch,l.mismatch] :: rows
    if let .step op yes no := e.proc.code[pc]! then
      if (e.cycles.rewrite? pc op yes no).isSome then rows := site "counter-cycle" pc :: rows
      if let .call name _ args _ := op then
        if let some callee := e.graph.findProc? name then
          if Native.FixedTripCalls.selects e.proc callee args then rows := site "fixed-trip-call" pc :: rows
  return rows.reverse

private def rustSites (graph : Checked) (root : String) (entry : Rust.EntryResults)
    (w : Optimizer.Procedure) : List Json := Id.run do
  let args := w.proc.decl.args.zipIdx.filterMap fun (_,i) =>
    if ScalarInputs.retainsFormal graph w.proc i then none else some i
  let fn := if root == w.proc.decl.name then Rust.Function.entry entry else
    .worker {decl := w.proc.decl, symbol := "worker", writebacks := args, octets := none, generic := false}
  let outputs := Optimizer.FrameOutputs.mk fn.writebacks fn.observed
  let mut rows := []
  for (pc,l) in w.patterns.predicates do rows := site "byte-predicates" pc [l.finish] :: rows
  for (pc,l) in w.patterns.strides do rows := site "guarded-strides" pc [l.left.back,l.right.back] :: rows
  for (pc,l) in w.patterns.tableScans do rows := site "table-scan" pc [l.finish] :: rows
  for (pc,l) in outputs.records w.proc do rows := site "record-validation" pc [l.back] :: rows
  for pc in [:w.proc.code.size] do
    if (w.patterns.equalFields.get? pc).isSome then rows := site "equal-fields" pc :: rows
  return rows.reverse

private def worker (names : List (ProcInstance × String)) (w : Optimizer.Procedure) (choices : List Json) : Json :=
  let original := names.find? (fun (_,symbol) => symbol == w.proc.decl.name)
  Json.mkObj [("procedure",toJson w.proc.decl.name),
    ("source_procedure",toJson ((original.map (·.1.name)).getD w.proc.decl.name)),
    ("instructions",toJson w.proc.code.size),
    ("candidates",toJson choices), ("accesses",toJson (accesses w))]

private def observe (source : Checked) (root target : String) (trusted : List String) : Result Json := do
  let all ← KeyLower.concreteInstances source root
  let concrete ← source.reachable root
  let names ← if (← KeyLower.sourceGraph? source all).isSome then pure []
    else do pure (← KeyLower.ConcreteImage.build source root all []).named
  let (bytes,workers) ← match target with
    | "c" => do
      let emit ← prepareExports source trusted
      let bytes := (← emit root "vive_probe" .external).code.utf8ByteSize
      let decl ← concrete.entry root
      let copied := decl.decl.args.head?.any fun s => s.live && s.ty == .owner
      let lowered ← Native.Lowering.prepare concrete root "vv_" copied (admittedByteLoans := true)
      pure (bytes,lowered.emitters.map fun e => worker names e.toProcedure (cSites e))
    | "rust" => do
      let bytes := (← Rust.prepare source false root).utf8ByteSize
      let plan ← Optimizer.run concrete root
      let p ← source.entry root
      let entry ← Rust.EntryResults.make p.decl (← p.decl.hostEntryResults true)
      pure (bytes,plan.procedures.map fun w => worker names w (rustSites plan.graph root entry w))
    | _ => throw s!"unknown target {target}"
  return Json.mkObj [("status",toJson "ok"), ("root",toJson root), ("target",toJson target),
    ("export_bytes",toJson bytes), ("procedures",toJson workers)]

private def write (path : String) (source : Checked) (root target : String) (trusted : List String) : IO Unit := do
  let report := match observe source root target trusted with
    | .ok value => value
    | .error detail => Json.mkObj [("status",toJson "export-error"), ("root",toJson root),
        ("target",toJson target), ("diagnostic",toJson detail)]
  IO.println (report.setObjVal! "source" (toJson path)).compress

def main (args : List String) : IO Unit := do
  if let ["batch", manifest] := args then
    for path in (← IO.FS.readFile manifest).splitOn "\n" do
      unless path.isEmpty do
        try
          let source ← Vive.Compiler.load path
          if source.procs.all (·.decl.isPrivate) then
            IO.println (Json.mkObj [("source",toJson path), ("status",toJson "no-public-roots")]).compress
          for proc in source.procs do
            unless proc.decl.isPrivate do
              for target in ["c","rust"] do write path source proc.decl.name target []
        catch err =>
          IO.println (Json.mkObj [("source",toJson path), ("status",toJson "source-error"),
            ("diagnostic",toJson err.toString)]).compress
    return
  let path :: root :: target :: trusted := args | throw (IO.userError "expected PATH ROOT TARGET [TRUSTED MODULES...] or batch MANIFEST")
  write path (← Vive.Compiler.load path) root target trusted
