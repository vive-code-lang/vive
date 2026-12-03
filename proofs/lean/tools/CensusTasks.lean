-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Scheduling.Admission
import ViveProofs.Scheduling.Lexical.Host.Owned.Observed
import ViveProofs.Scheduling.Lexical.Host.Client

/-! Validate lexical task parents and public host calls against exactly the input program
    admitted by the census query, including configured grants. -/
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open Vive.Surface.Concurrency (scopes checkedStatements)
open Vive.JsonOutput (Value encode object)
open ViveProofs.Scheduling

private def domains (nominal : Bool) : List String :=
  if nominal then ["Input words satisfy the source parameter types"] else []

private def unsupported (why : String) : Value :=
  object [("status",encode "unsupported"),("firstUnsupported",encode why)]

private def verdict {α : Type} [Admission.Origin α] {src : Result α}
    (cert : Result (Admission.Catalog src built root target nominal)) : Value :=
  match cert with
  | .error why => unsupported why
  | .ok c =>
    let free := c.unrestricted
    let assumptions := ["Arguments use the checked parent ABI"] ++
      domains nominal ++
      (if free then [] else ["Editable input ranges are disjoint from other input ranges"])
    let launches := c.keys.map (fun (group,job) => object [("scope",encode group),("worker",encode job)])
    object [("status",encode "proved"),("theorem",encode "ViveProofs.Scheduling.Admission.Catalog.results"),
      ("assumptions",encode assumptions),("unrestricted",encode free),("launches",encode launches)]

private def task {α : Type} [Admission.Origin α] (src : Result α) (built : Checked) (name target : String) : Value :=
  let check := fun nominal => Admission.translate src (.ok built) name target nominal >>= Admission.catalog
  match check false with
  | .ok cert => verdict (.ok cert)
  | .error _ => verdict (check true)

private def observed (ns : String) (nominal : Bool) : Value :=
  let claim := ns ++ (if nominal then ".nominal_iff" else ".public_iff")
  object [("status",encode "proved"),("theorem",encode claim),
    ("assumptions",encode (domains nominal)),("unrestricted",encode (!nominal))]

private def ownedHost (cat : Catalog) (p : Checked) (target why : String) : Value :=
  if (Lexical.Host.Owned.certify cat p target).isOk then
    object [("status",encode "proved"),("theorem",encode "ViveProofs.Scheduling.Lexical.Host.Owned.observed_iff"),
      ("assumptions",encode ([] : List String)),("unrestricted",encode true)]
  else unsupported why

private def suppliedHost (cat : Catalog) (p : Checked) (target : String) : Value :=
  let ns := "ViveProofs.Scheduling.Lexical.Host.Client"
  match Lexical.Host.Client.certify cat p target with
  | .ok _ => observed ns false
  | .error _ =>
    match Lexical.Host.Client.certify cat p target true with
    | .ok _ => observed ns true
    | .error why => ownedHost cat p target why

private def retainedHost (cat : Catalog) (p : Checked) (target : String) : Value :=
  let ns := "ViveProofs.Scheduling.Lexical.Host.Layout"
  match Lexical.Host.Layout.certify cat p target with
  | .ok _ => observed ns false
  | .error _ =>
    match Lexical.Host.Layout.certify cat p target true with
    | .ok _ => observed ns true
    | .error _ => suppliedHost cat p target

private def fileHost (src : Result Vive.Surface.Frontend) (cat : Catalog) (p : Checked) (name target : String) : Value :=
  let ns := "ViveProofs.Scheduling.Lexical.Host"
  let check := fun nominal =>
    (Lexical.Host.certify src (.ok p) name target nominal).toOption.any (·.standard)
  if check false then observed ns false
  else if check true then observed ns true
  else retainedHost cat p target

private def field (key : String) (entries : Array (String × Value)) :=
  if entries.isEmpty then [] else [(key,object entries.toList)]

private def rows (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog)
    (checkTask checkHost : String → String → Value) : List (String × Value) := Id.run do
  let mut tasks := #[]
  let mut hosts := #[]
  for q in p.procs do
    unless owned q && Typing.body q do continue
    let target := q.decl.name
    let .ok (some (.value row)) := cat target | continue
    if row.adapter?.isSome then continue
    let name := row.fn.decl.name.text
    if (checkedStatements row.fn).any (·.any (fun s => !(scopes s).isEmpty)) then
      tasks := tasks.push (target,checkTask name target)
    if !q.decl.isPrivate && q.decl.params.isEmpty then
      hosts := hosts.push (target,checkHost name target)
  return field "sourceTasks" tasks ++ field "sourceHost" hosts

private def retained (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog) :=
  rows p owned cat (fun _ target => task (.ok cat) p target target) (fun _ target => retainedHost cat p target)

/-- Scope parents are identified by their authored body. The
    public host cohort consists of local, concrete public value
    declarations with a retained body. For a package, input.root
    names the owning identity. -/
def sourceTasks (input : Coverage.FileInput) : List (String × Value) :=
  let p := input.program
  let owned := fun (q : CheckedProc) => q.decl.origin == input.root
  match input.evidence with
  | .standalone (some files) =>
    let src := Thunk.mk fun _ => Vive.Compiler.Correspondence.Lexical.resolveFiles files
    let cat := fileCatalog files p
    rows p owned cat (fun name target => task src.get p name target) (fun name target => fileHost src.get cat p name target)
  | .standalone none => []
  | .client catalog => retained p owned catalog
  | .package units sources =>
    let here := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (input.root ++ "/")
    retained p here (packageCatalog sources p units)

end Census
