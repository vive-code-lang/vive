-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits
import ViveProofs.Expressions.Components
import ViveProofs.Expressions.Resources
import ViveProofs.Expressions.Packages.Capture
import ViveProofs.Expressions.Packages.Execution

/-! Reinterpret local value bodies from the captured text. The program
    obtained from the census query is the deployment, including any
    configured grants or package selection. A successful row records
    the theorem on that exact input and the supplier assumptions. -/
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
  route : String
  supplier : String
  result : String
  assumptions : List String := []

def Claim.json (claim : Claim) (name : String) :=
  object [("status",encode "proved"),("direction",encode "equivalence"),
    ("name",encode name),("route",encode claim.route),("supplier",encode claim.supplier),
    ("theorem",encode ("ViveProofs.Expressions." ++ claim.result)),("assumptions",encode claim.assumptions)]

private def named : String := "Named labelled statements reconstructed from source documents"
private def reconstructed : String := "Framed supplier graph from a separate compiler and Whole replay on source documents"
private def import_ : String := "Local manifest declarations with explicit logical imports and dependency archives"

private def components : Claim := ⟨"components",named,"Views.Translation.evaluate_iff",[]⟩
private def hosted : Claim := ⟨"hosted",named,"Views.Translation.hosted_iff",["Native replies conform to their declared word frames"]⟩
private def resource : Claim := ⟨"resource",reconstructed,"Resources.Certificate.emits_iff",
  ["The initial frame supplies its declared shapes and occupied positions","Native replies satisfy the declared types on valid inputs"]⟩
private def manifest : Claim := ⟨"manifest",import_,"Packages.Resolved.emits_iff",["Input arguments satisfy the declared parameter domains"]⟩

abbrev Probe (p : Checked) := (key : String) → Selection p key → String → Result Claim

def probe (text : Resources.Text) : Probe p :=
  let plain := Thunk.mk fun _ => match text with
    | .file d => Clients.standalone d
    | .client c => c.read
  let supplied := Thunk.mk fun _ => text.read
  fun key s name => do
    match s.components plain.get name with
    | .ok _ => return components
    | .error why =>
      if s.graph.procs.any (·.decl.nativeLeaf.isSome) && (s.components plain.get name true).isOk then return hosted
      let proof : Result (Resources.Certificate text (.ok p) name key) := s.resource (supplied.get name) name
      proof.map (fun _ => resource) |>.mapError fun e => why ++ " / " ++ e

def package (src : Result Packages.Text) : Probe p :=
  let meanings := Thunk.mk fun _ => src.bind Packages.Text.read
  fun _ s name => (s.manifest meanings.get name).map fun _ => manifest

private def report (result : Result Claim) (name : String) :=
  match result with
  | .ok claim => claim.json name
  | .error why => object [("status",encode "unsupported"),("name",encode name),("firstUnsupported",encode why)]

abbrev Fields := List (String × Value)

def rows (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog) (source : Probe p) : Fields := Id.run do
  let obtain_ := select p
  let mut results := #[]
  for q in p.procs do
    unless owned q && Typing.body q && q.decl.params.isEmpty do continue
    let target := q.decl.name
    let .ok (some (.value row)) := cat target | continue
    if row.adapter?.isSome then continue
    let name := row.fn.decl.name.text
    let verdict := (obtain_ target).bind fun selected => source target selected name
    results := results.push (target,report verdict name)
  if results.isEmpty then return []
  return [("sourceText",object results.toList)]

end Census.Text
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open ViveProofs.Expressions

def fileText (input : Coverage.FileInput) : Text.Fields :=
  match input.evidence with
  | .standalone (some files) =>
    let source := Text.probe (.file (.capture files))
    Text.rows input.program (Coverage.ownedByFile input.root) (fileCatalog files input.program) source
  | _ => []

def clientText (input : Coverage.FileInput) (snapshot : ViveProofs.Supplied.Snapshot) : Text.Fields :=
  match input.evidence with
  | .client cat =>
    let source := Text.probe (.client (.capture snapshot))
    Text.rows input.program (Coverage.ownedByFile input.root) cat source
  | _ => []

def packageText (input : Vive.Editor.Edits.Program) (identity : String) : Text.Fields :=
  match input.evidence with
  | .package units sources =>
    let text := input.project?.elim (.error "missing package documents") fun project => Packages.Text.capture project identity
    let owned := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (identity ++ "/")
    Text.rows input.checked owned (packageCatalog sources input.checked units) (Text.package text)
  | _ => []

end Census
