-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.History
import ViveProofs.Expressions.Behavior
import ViveProofs.Expressions.Results
import ViveProofs.Ownership.Results.Deployment
import ViveProofs.Ownership.Termination
import ViveProofs.Expressions.Resources
import ViveProofs.Expressions.Packages.Capture
import ViveProofs.Expressions.Packages.Execution
import ViveProofs.Expressions.PublicDomains

/-! Reinterpret local value bodies from the captured text. The program
    obtained from the census query is the deployment, including any
    configured grants or package selection. Each eligible authored value worker receives distinct verdicts for
    finite results, possible divergence, termination and declared result shapes.
    A successful verdict identifies its theorem and assumptions. -/
namespace Census.Text
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open Vive.JsonOutput (Value encode object)
open ViveProofs.Expressions

structure Selection (input : Checked) (target : String) where
  graph : Checked
  names : Vive.Compiler.Correspondence.Selection.Names
  selected : input.prepareRoots target = .ok (graph,names)

def select (p : Checked) : (target : String) → Result (Selection p target) :=
  let lookup := p.prepareRoots
  fun k => match h : lookup k with
    | .error why => .error why
    | .ok (g,n) => .ok ⟨g,n,h⟩

def Selection.components (s : Selection p k) (read : Result Clients.Sources) (name : String) (hosted := false)
    : Result (Views.Translation Components.meaning read (.ok p) name k hosted) := do
  match read with
  | .error why => throw why
  | .ok front =>
    let cert ← Lexical.Borrowed.certifyComponents front.client front.library s.graph s.names name k front.direct hosted
    return ⟨⟨front,rfl,p,rfl,s.graph,s.names,s.selected⟩,cert⟩

def Selection.resource (s : Selection p k) (src : Result Resources.Meaning) (name : String) :
    Result (Resources.Translation src (.ok p) name k) := do
  match src with
  | .error why => throw why
  | .ok m =>
    let cert ← Resources.verify m s.graph s.names name k
    return ⟨m,rfl,p,rfl,s.graph,s.names,s.selected,cert⟩

def Selection.manifest (s : Selection p k) (src : Result Packages.Meaning) (name : String) :
    Result (Packages.Resolved src (.ok p) name k) := do
  match src with
  | .error why => throw why
  | .ok m =>
    let cert ← m.verify p s.graph s.names name k
    return ⟨⟨m,rfl,p,rfl,s.graph,s.names,s.selected⟩,cert⟩

structure Claim where
  status : String := "proved"
  route : String
  supplier : String
  result : String
  assumptions : List String := []
  attributes : List (String × Value) := []

def Claim.json (claim : Claim) (name direction : String) :=
  let statement := if claim.result.startsWith "ViveProofs." then claim.result else "ViveProofs.Expressions." ++ claim.result
  let direction := if claim.status == "refuted" then "nontermination" else direction
  object ([("status",encode claim.status),("direction",encode direction),("name",encode name),("route",encode claim.route),
    ("supplier",encode claim.supplier),("theorem",encode statement),("assumptions",encode claim.assumptions)] ++
    claim.attributes)

private def named : String := "Named labelled statements reconstructed from source documents"
private def reconstructed : String := "Framed supplier graph from a separate compiler and Whole replay on source documents"
private def import_ : String := "Local manifest declarations with explicit logical imports and dependency archives"

private def components : Claim := {route := "components",supplier := named,result := "Views.Translation.evaluate_iff"}
private def hosted : Claim where
  route := "hosted"
  supplier := named
  result := "Views.Translation.hosted_iff"
  assumptions := ["Native replies conform to their declared word frames"]

private def resource : Claim where
  route := "resource"
  supplier := reconstructed
  result := "Resources.Certificate.emits_iff"
  assumptions := ["The initial frame supplies its declared shapes and occupied positions","Native replies satisfy the declared types on valid inputs"]

private def manifest : Claim where
  route := "manifest"
  supplier := import_
  result := "Packages.Resolved.emits_iff"
  assumptions := ["Input arguments satisfy the declared parameter domains"]


private def carriers := "Arguments supply the declared word and view carriers"
private def payload := "The selected invocation returns an encoded logical payload"
structure Claims where
  finite : Claim
  divergence : Result Claim
  domains : Result Claim
  termination : Result Claim

private def termination (effort : Nat) {meaning : α → Lexical.Borrowed.Program}
    (w : Views.Translation meaning src built name key enabled nominal fmt) (finite : Claim) (declared : Bool) : Result Claim := do
  let verdict ← Classification.assess (src.map meaning) name w.graph.procs.length effort
  if let .inr witness := verdict then
    let premises := if enabled then ["Native replies conform to their declared word frames"] else []
    return {finite with
      status := "refuted"
      result := "Classification.Counterexample.compiled"
      assumptions := premises
      attributes := [("witnessInputs",encode (witness.args.map UInt64.toNat)),("sourceTheorem",encode "ViveProofs.Expressions.Classification.Counterexample.source")]}
  let source := [("sourceTheorem",encode "ViveProofs.Expressions.Convergence.Ranked.finite"),("conclusion",encode "ordinaryReturnOrRefusal")]
  let attrs := if enabled then source else ("budgetTheorem",encode "ViveProofs.Expressions.Convergence.stable")::source
  let provider := if enabled then ["Native frames admit a reply at every request"] else []
  return {finite with
    result := if declared then "Convergence.hosted" else "Convergence.total"
    assumptions := carriers :: finite.assumptions ++ provider
    attributes := attrs}

private def packet (effort : Nat) {meaning : α → Lexical.Borrowed.Program}
    (w : Views.Translation meaning src built name key withHost nominal fmt) (finite : Claim) (statement : String) (shape : Result β) (declared := false) : Claims :=
  let d := if withHost then "Progress.hosted_iff" else "Progress.compiled_iff"
  let protocol := if declared then "HostContracts.compiled_iff" else "Protocol.compiled_iff"
  let history := if declared then "History.hosted_iff" else "History.compiled_iff"
  let behavior := if declared then "Behavior.Values.hosted" else "Behavior.Values.guarantee"
  let all := [
    ("behaviorTheorem",encode ("ViveProofs.Expressions." ++ behavior)),
    ("requestTheorem",encode "ViveProofs.Expressions.Requests.issued_iff"),
    ("protocolTheorem",encode ("ViveProofs.Expressions." ++ protocol)),
    ("historyTheorem",encode ("ViveProofs.Expressions." ++ history))]
  ⟨finite, .ok {finite with result := d, assumptions := carriers :: finite.assumptions, attributes := all},
    shape.map (fun _ => {finite with result := statement, assumptions := payload :: finite.assumptions}),termination effort w finite declared⟩

private def nominal (worker : Resources.Certificate t compiled name target) (c : ViveProofs.Ownership.Results.ResultProof t name) : Claim :=
  let (mode,needed) := match c.selected.mode with
    | .arbitrary => ("arbitrary",[])
    | .carriers => ("carriers",["The framed supplier presents the declared live word fields and references at its selected exit"])
    | .signatures => ("signatures",["The framed supplier satisfies declared value profiles, nominal payloads and returned grants"])
  let (inputs,params) := if c.selected.proof.typed then ("declared",["The lexical inputs satisfy their declared nominal profiles"]) else ("arbitrary",[])
  let base := "The selected invocation returns on the successful exit" :: resource.assumptions
  let requirements := [("sourceSupplierMode",encode mode),("sourceDomainInputs",encode inputs)]
  match ViveProofs.Ownership.Results.endorse c worker with
  | .error _ =>
    {resource with
      result := "ViveProofs.Ownership.Results.ResultProof.deployed"
      assumptions := base ++ params ++ needed
      attributes := requirements ++ [("supplierMode",encode mode),("domainInputs",encode inputs)]}
  | .ok e =>
    let scope := if e.needs then "declared" else if e.roles.isEmpty then "parametric" else "typed"
    let input := if e.needs then ["The input satisfies the declared parameter profiles with the physical interpretation of each nominal type"] else []
    {resource with
      result := "ViveProofs.Ownership.Results.Endorsement." ++ scope
      assumptions := base ++ input
      attributes := requirements ++ [("supplierMode",encode "typed"),("domainInputs",encode (if e.needs then "declared" else "physical")),
        ("deploymentMode",encode scope),("nominalRoles",encode (e.roles.map toString))]}

abbrev Probe (p : Checked) := (key : String) → Selection p key → String → Result Claims

private def observations (c : Resources.Certificate text built name key) : Claim :=
  let attrs := match c.protocol with
    | .error e => [("protocolUnsupported",encode e),("historyTheorem",encode "ViveProofs.Expressions.Resources.Interactions.compiled_iff")]
    | .ok _ =>
      let exact_ := if c.inert then [
        ("behaviorTheorem",encode "ViveProofs.Expressions.Behavior.Owned.guarantee"),
        ("faultMemoryTheorem",encode "ViveProofs.Expressions.Resources.Protocol.incident_iff")] else if c.ordered then [
        ("behaviorTheorem",encode "ViveProofs.Expressions.Behavior.Owned.ordered"),
        ("faultMemoryTheorem",encode "ViveProofs.Expressions.Resources.Protocol.ordered_iff")] else []
      [("protocolTheorem",encode "ViveProofs.Expressions.Resources.Protocol.compiled_iff"),
       ("requestTheorem",encode "ViveProofs.Expressions.Resources.Requests.issued_iff"),
       ("historyTheorem",encode "ViveProofs.Expressions.Resources.Interactions.history_iff"),
       ("protocolInputs",encode "ViveProofs.Expressions.Resources.Text.accepts")] ++ exact_
  {resource with result := "Resources.Certificate.diverges_iff", attributes := attrs}

private def resourceTermination (theorem_ : String) : Claim :=
  let stem := "ViveProofs.Ownership.Termination." ++ theorem_
  {resource with
    result := stem ++ ".deployed"
    attributes := [("sourceTheorem",encode (stem ++ ".source")),("conclusion",encode "noInfiniteExecution")]}

private def resourceOrder (worker : Resources.Certificate t built name key) : Result Claim :=
  let normalized := resourceTermination "Normalized"
  match ViveProofs.Ownership.Termination.check worker.meaning name with
  | .ok _ => .ok normalized
  | .error why =>
    match ViveProofs.Ownership.Termination.Models.verified worker.verified with
    | .error _ => .error why
    | .ok proof =>
      if proof.inputs.isEmpty then .ok normalized
      else
        let c := resourceTermination "Models.Certificate"
        .ok {c with
          status := "conditional"
          assumptions := c.assumptions ++ ["The designated inputs satisfy their listed library representations"]
          attributes := c.attributes ++ [
            ("representationInputs",proof.requirements),("inputPredicate",encode "ViveProofs.Ownership.Termination.Models.Satisfies")]}

private def owning (text : Resources.Text) : Probe p :=
  let syntax_ := text.declarations
  let read := text.interpreter syntax_
  let profiles : Result (ViveProofs.Ownership.Results.Reader text) := match h : syntax_ with
    | .ok data => .ok (ViveProofs.Ownership.Results.Reader.fromDeclarations (text := text) data h)
    | .error e => .error e
  fun key s name => do
    let proof : Result (Resources.Certificate text (.ok p) name key) := s.resource (read name) name
    let worker ← proof
    let domains := profiles.bind fun r => r.check name
    return ⟨resource,.ok (observations worker),domains.map (nominal worker),resourceOrder worker⟩

private def bytes (xs : List (String × String)) := xs.foldl (fun sum v => sum + v.2.utf8ByteSize) 0

def probe (text : Resources.Text) : Probe p :=
  let effort := match text with
    | .file d => bytes d.texts
    | .client c => bytes c.documents.toList
  let plain := Thunk.mk fun _ => match text with
    | .file d => Clients.standalone d
    | .client c => c.read
  let shape := Thunk.mk fun _ => ViveProofs.Expressions.Results.components plain.get
  let supplied := Thunk.mk fun _ => owning (p := p) text
  fun key s name => do
    match s.components plain.get name with
    | .ok cert => return packet effort cert components "Results.Certificate.compiled" (shape.get name)
    | .error why =>
      if s.graph.procs.any (·.decl.nativeLeaf.isSome) then
        if let .ok cert := s.components plain.get name true then
          return packet effort cert hosted "Results.Certificate.hosted" (shape.get name) (decide (HostContracts.Covers cert.front cert.graph))
      (supplied.get key s name).mapError fun e => why ++ " / " ++ e

def package (src : Result Packages.Text) : Probe p :=
  let effort := (src.map fun d => bytes d.files.toList).toOption.getD 0
  let meanings := Thunk.mk fun _ => src.bind Packages.Text.read
  let profiles := Thunk.mk fun _ => ViveProofs.Expressions.Results.imported meanings.get
  fun _ s name => do
    let cert ← s.manifest meanings.get name
    return packet effort cert manifest "Results.Manifest.compiled" (profiles.get name)

private def report (result : Result Claim) (name : String) (direction := "equivalence") :=
  match result with
  | .ok claim => claim.json name direction
  | .error why => object [("status",encode "unsupported"),("name",encode name),("firstUnsupported",encode why)]

abbrev HostProbe (p : Checked) := (name target : String) → ViveProofs.Scheduling.Lexical.Host.Target p target → Result Claim

private def publicClaim (route family : String) (view : PublicDomains.Interface) (nominal := false) : Claim :=
  let packet := view.encoding == .packet
  {
    route := route
    supplier := "Public host runner and its bound arguments"
    result := "PublicDomains." ++ family ++ (if packet then ".packet" else ".published")
    assumptions := ["The public host runner returns a successful report"] ++
      (if nominal then ["Input words satisfy the declared parameter domains"] else [])
    attributes := [("encoding",encode (if packet then "packet" else "split")),("domainInputs",encode (if nominal then "declared" else "host"))]
  }

def hosts (src : Resources.Text) : HostProbe p :=
  let check := PublicDomains.query src p
  fun n t h => do
    let c ← check n t h
    let route := match c.reader with | .components => "components" | .resource => "resource"
    return publicClaim route "Issued" c.proof.view

def packages (src : Result Packages.Text) : HostProbe p :=
  let check := PublicDomains.linked (src.bind Packages.Text.read) p
  fun n t h => do
    let c ← check n t h
    return publicClaim "manifest" "PackageProof" c.proof.view c.nominal

abbrev Fields := List (String × Value)

def rows (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog) (source : Probe p) (public_ : HostProbe p) : Fields := Id.run do
  let obtain_ := select p
  let mut results := #[]
  let mut divergence := #[]
  let mut totals := #[]
  let mut domains := #[]
  let mut published := #[]
  for q in p.procs do
    unless owned q && Typing.body q && q.decl.params.isEmpty do continue
    let target := q.decl.name
    let .ok (some (.value row)) := cat target | continue
    if row.adapter?.isSome then continue
    let name := row.fn.decl.name.text
    let verdict := (obtain_ target).bind fun selected => source target selected name
    results := results.push (target,report (verdict.map Claims.finite) name)
    divergence := divergence.push (target,report (verdict.bind Claims.divergence) name)
    totals := totals.push (target,report (verdict.bind Claims.termination) name "termination")
    domains := domains.push (target,report (verdict.bind Claims.domains) name "preservation")
    if let .ok host := ViveProofs.Scheduling.Lexical.Host.prepare p target then
      published := published.push (target,report (public_ name target host) name "preservation")
  if results.isEmpty then return []
  return [("sourceText",object results.toList),("sourceDivergence",object divergence.toList),("sourceDomains",object domains.toList),
    ("sourceTermination",object totals.toList),("sourceHostDomains",object published.toList)]

end Census.Text
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open ViveProofs.Expressions

def fileText (input : Coverage.FileInput) : Text.Fields :=
  match input.evidence with
  | .standalone (some source) =>
    let src := Resources.Text.file (.capture source.toFiles)
    Text.rows input.program (Coverage.ownedByFile input.root) (source.catalog input.program) (Text.probe src) (Text.hosts src)
  | _ => []

def clientText (input : Coverage.FileInput) (snapshot : ViveProofs.Supplied.Snapshot) : Text.Fields :=
  match input.evidence with
  | .client cat =>
    let src := Resources.Text.client (.capture snapshot)
    Text.rows input.program (Coverage.ownedByFile input.root) cat (Text.probe src) (Text.hosts src)
  | _ => []

def packageText (input : Vive.Editor.Edits.Program) (identity : String) : Text.Fields :=
  match input.evidence with
  | .package units sources =>
    let text := input.project?.elim (.error "missing package documents") fun project => Packages.Text.capture project identity
    let owned := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")
    Text.rows input.checked owned (packageCatalog sources input.checked units) (Text.package text) (Text.packages text)
  | _ => []

end Census

