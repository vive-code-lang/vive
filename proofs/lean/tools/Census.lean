-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits
import Vive.Compiler.Coverage.File
import ViveProofs.Specification
import CensusBatch
import CensusGrammar
import CensusComposition
import CensusTasks
import CensusCommands
import CensusText
import CensusKeys
import CensusResident
import CensusSlices

/-! Capture the original execution and source witnesses, including failures.
Each query starts from the same inputs as the compiler's coverage command.
The positive specification result comes from its reader, with the selected
workers and their external leaves taken from the returned certificate. -/

namespace Census
open Vive Core Compiler Compiler.Correspondence
open Vive.JsonOutput (Value encode object)

structure Request where
  path : String
  provider : Option String := none
  grants : Option String := none
  packages : Option (Array Editor.PackageInput) := none
  deriving Lean.FromJson

variable {t : ViveProofs.Surface.Selected input src catalog root}

/-- Compile the same probe against both readers. The original API supplies
    the frame proof directly. The pool reader indexes coverage by storage. -/
private def storage (cert : ViveProofs.Specification.Certificate t) : String := by
  first
  | exact ((reprStr cert.storage).splitOn ".").getLast!
  | have _ : ViveProofs.Execution.Covers ({} : ProofReport.EntryChecks t.graph root) := cert.covered
    exact "frame"

private def selected (cert : ViveProofs.Specification.Certificate t) : Value :=
  let members := t.whole.members
  let authored := (members.find? (·.proc.decl.name == root)).bind (·.authored)
  let kind := match authored with
    | some (.framed _) => "framed"
    | some (.value _) => "value"
    | none => "core"
  let providers := members.filterMap fun m =>
    if m.actual.decl.nativeLeaf.isSome then some m.chosen.decl.sourceName else none
  object <| [("status",encode "certified"),("workers",encode members.length),("rootKind",encode kind),
    ("providers",encode providers),("storage",encode (storage cert)),
    ("usesSchedule",encode (t.graph.procs.any Capabilities.usesSchedule)),
    ("parallelGates",encode (t.graph.procs.any Parallel.hasGate))] ++
    keyClaims t.selection ++ residentClaims t.selection ++ sliceClaims t.selection

private def failure (why : String) : Value :=
  object [("status",encode "unsupported"),("error",encode why)]

private structure Probe where
  query : String → Value
  inventory : Option Value

private def direct (f : String → Value) : Probe := ⟨f, none⟩

private def complete (roots : List String) (get : (name : String) → name ∈ roots → Value) : Probe :=
  let report := object [("status",encode "certified"),("roots",encode roots)]
  let query := fun name =>
    if h : name ∈ roots then get name h
    else failure s!"{name}: absent from the compiled inventory"
  ⟨query, some report⟩

/-- Reuse the module certificate when it contains every root. On failure,
    keep the first module error and query each root for its own result. -/
private def attempt (fallback : Unit → Probe) (cert : Result α) (accept : α → Probe) : Probe :=
  match cert with
  | .ok c => accept c
  | .error why => ⟨(fallback ()).query, some (failure why)⟩

open ViveProofs.Specification in
private def fileProbe (files : Vive.Source.Files) (configure : Program → Result Program) : Probe :=
  let fallback := fun (_ : Unit) =>
    let read := FileReader.reader files configure
    direct fun root => match read.get root with
      | .ok c => selected c.certificate
      | .error why => failure why
  by
    first
    | exact attempt fallback (certifyModule files configure) fun c =>
        complete c.roots fun n h => selected (c.get n h).certificate
    | exact fallback ()

open ViveProofs.Specification in
private def packageProbe (units : List Package.Unit) (sources : List Package.Admitted)
    (_identity : String) : Probe :=
  let fallback := fun (_ : Unit) =>
    direct fun root => match certifyPackage units sources root with
      | .ok c => selected c.certificate
      | .error why => failure why
  by
    first
    | exact attempt fallback (certifyPackageModule units sources _identity) fun c =>
        complete c.roots fun n h => selected (c.get n h).certificate
    | exact fallback ()

open ViveProofs.Specification in
private def specification (p : Checked) (evidence : Coverage.Evidence)
    (configure : Program → Result Program := pure) (identity : String := "") : Probe :=
  match evidence with
  | .standalone (some files) => fileProbe files configure
  | .standalone none => direct fun _ => failure "missing source snapshot"
  | .package units sources => packageProbe units sources identity
  | .client catalog =>
    direct fun root => match ViveProofs.Surface.select p (Selection.standalone p) catalog root with
      | .error why => failure why
      | .ok t =>
        match check t with
        | .ok c => selected c
        | .error why => failure why

/-- Record the starting point of the client proof. New readers replay both
    sets of captured sources. Earlier revisions start from the admitted graph. -/
private def clientProbe (_client _library : String) (_admitted : Coverage.FileInput)
    (configure : Program → Result Program) :
    IO (Probe × Value × List (String × Value)) := by
  first
  | exact do
      let s ← ViveProofs.Supplied.Snapshot.load _client _library
      let supplied (reader : String) := object [("reader", encode reader),
        ("client", object (s.client.logicalFiles.toList.map fun (label, path) => (label, encode path))),
        ("library", encode (s.library.sourceTexts.map Prod.fst))]
      -- A mixed client captures its providers inside one file graph.
      if let .standalone _ := _admitted.evidence then
        return (specification _admitted.program _admitted.evidence configure, supplied "Specification.certify", fileText _admitted)
      let fallback := fun (_ : Unit) =>
        direct fun root => match ViveProofs.Specification.certifyClient s root with
          | .ok c => selected c.certificate
          | .error why => failure why
      let probe : Probe := by
        first
        | exact attempt fallback (ViveProofs.Specification.certifyClientModule s) fun c =>
            complete c.roots fun n h => selected (c.get n h).certificate
        | exact fallback ()
      return (probe, supplied "Specification.certifyClient", clientText _admitted s)
  | exact pure (specification _admitted.program _admitted.evidence configure,
      object [("reader", encode "Specification.check")], [])

private def classify (q : CheckedProc) : String :=
  if q.decl.isMethod then "method"
  else if q.decl.nativeLeaf.isSome then "nativeLeaf"
  else if !q.decl.params.isEmpty then "generic"
  else "concrete"

private def payload (v : Value) : Value :=
  match v with
  | .object fields => object (fields.filter fun (key,_) => key == "proofs" || key == "nativeTrust")
  | _ => object [("error",encode "missing coverage row")]

/-- Use the inventory's shared selection index. If one root prevents a
    complete inventory, retry separately to keep the other results. -/
private def claims (p : Checked) (evidence : Coverage.Evidence) (roots : List CheckedProc) :
    Std.HashMap String Value :=
  let rows := match Coverage.entries p roots evidence with
    | .ok (.object [("exports", .array fields)]) => fields.map payload
    | _ => roots.map fun q => match Coverage.entries p [q] evidence with
      | .ok (.object [("exports", .array [v])]) => payload v
      | .ok _ => object [("error",encode "missing coverage row")]
      | .error why => object [("error",encode why)]
  Std.HashMap.ofList ((roots.map (·.decl.name)).zip rows)

private def entry (probe : Probe) (claims : Std.HashMap String Value) (q : CheckedProc) : Value :=
  let d := q.decl
  let label := [("procedure",encode d.name),("sourceName",encode d.sourceName),
                ("location",encode d.location),("kind",encode (classify q)),("private",encode d.isPrivate)]
  if Typing.body q && d.params.isEmpty then
    object (label ++ [("specification",probe.query d.name),("coverage",claims[d.name]!)])
  else object label

private def survey (p : Checked) (owned : CheckedProc → Bool) (evidence : Coverage.Evidence)
    (probe : Probe) (fields : List (String × Value)) : Value :=
  let procs := p.procs.filter owned
  let results := claims p evidence (procs.filter fun q => Typing.body q && q.decl.params.isEmpty)
  object ([("declarationTyping",Coverage.declaredTyping p),
    ("local",encode (procs.map (entry probe results)))] ++
    probe.inventory.toList.map ("moduleCertificate", ·) ++ fields)

def query (job : Request) : IO Value := do
  if let some packages := job.packages then
    let input ← Editor.Edits.load ⟨job.path,packages,[]⟩
    let identity := (packages.back?.map (·.request.identity)).getD ""
    let owned := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")
    let probe := specification input.checked input.evidence (identity := identity)
    let fields := sourceTasks ⟨input.checked,identity,input.evidence⟩ ++
      packageText input identity ++ sourceCommands input identity
    return survey input.checked owned input.evidence probe fields
  let input ← Coverage.loadFile job.path (job.provider.map System.FilePath.mk) job.grants
  let scan := survey input.program (fun q => q.decl.origin == input.root) input.evidence
  let fields := [("grammar", ← grammar input)] ++ (← composition input) ++ sourceTasks input
  let configure := job.grants.elim pure HostOwned.bindMetadata
  if let some lib := job.provider then
    let (probe, supplied, text) ← clientProbe job.path lib input configure
    return scan probe (("supplied", supplied) :: fields ++ text)
  return scan (specification input.program input.evidence configure) (fields ++ fileText input)
end Census

def main : IO Unit := do
  let req ← IO.ofExcept <| (Lean.Json.parse (← (← IO.getStdin).getLine)).bind Lean.fromJson?
  let result ← try Census.query req catch err => pure <| Vive.JsonOutput.object [("unavailable",.string err.toString)]
  IO.println result.compress
