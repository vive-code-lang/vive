-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Scheduling.Admission
import ViveProofs.Scheduling.Lexical.Host.Owned.Diagnostic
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

private def inputs (nominal free : Bool) :=
  ["Arguments use the checked parent ABI"] ++ domains nominal ++
    (if free then [] else ["Editable input ranges are disjoint from other input ranges"])

private def streamVerdict {α : Type} [Admission.Origin α] {src : Result α}
    (cert : Result (Admission.Dynamic.Certificate src built root target nominal)) : Value :=
  match cert with
  | .error why => unsupported why
  | .ok c =>
    let claim := "ViveProofs.Scheduling.Admission.Dynamic.Certificate"
    object [("status",encode "proved"),("theorem",encode (claim ++ ".results")),("timing",encode (claim ++ ".exact_iff")),
      ("deadline",encode "ViveProofs.Scheduling.Admission.Dynamic.Deadline.measured_iff"),
      ("enumeration",encode "ViveProofs.Scheduling.Admission.Dynamic.Enumeration.results"),
      ("history",encode "ViveProofs.Scheduling.Admission.Dynamic.History.actual"),
      ("total",encode (claim ++ ".total_iff")),("divergence",encode (claim ++ ".possible_iff")),
      ("assumptions",encode (inputs nominal c.unrestricted)),("unrestricted",encode c.unrestricted)]

private def verdict {α : Type} [Admission.Origin α] {src : Result α}
    (cert : Result (Admission.Catalog src built root target nominal)) : Value :=
  let stream := match Admission.Dynamic.certify src built root target with
    | .ok dynamic => streamVerdict (.ok dynamic)
    | .error _ => streamVerdict (Admission.Dynamic.certify src built root target true)
  match cert with
  | .error why => object [("status",encode "unsupported"),("firstUnsupported",encode why),("stream",stream)]
  | .ok c =>
    let free := c.unrestricted
    let assumptions := inputs nominal free
    let launches := c.keys.map (fun (group,job) => object [("scope",encode group),("worker",encode job)])
    object [("status",encode "proved"),("theorem",encode "ViveProofs.Scheduling.Admission.Catalog.results"),
      ("assumptions",encode assumptions),("unrestricted",encode free),("launches",encode launches),("stream",stream)]

private def task {α : Type} [Admission.Origin α] (src : Result α) (built : Checked) (name target : String) : Value :=
  let check := fun nominal => Admission.translate src (.ok built) name target nominal >>= Admission.catalog
  match check false with
  | .ok cert => verdict (.ok cert)
  | .error _ => verdict (check true)

private def observed (ns : String) (nominal : Bool) : Value :=
  let claim := ns ++ (if nominal then ".nominal_iff" else ".public_iff")
  object [("status",encode "proved"),("theorem",encode claim),
    ("assumptions",encode (domains nominal)),("unrestricted",encode (!nominal))]

private abbrev Front := Option (Thunk (Result Vive.Surface.Frontend))

private def layouts {α : Type} [Admission.Origin α] [Lexical.Host.Layout.Interface α]
    (entry : Lexical.Host.Target input name) (src : α) (ns : String) : Result Value :=
  match Lexical.Host.Layout.check entry src with
  | .ok _ => .ok (observed ns false)
  | .error _ => (Lexical.Host.Layout.check entry src true).map fun _ => observed ns true

private def host (src : Front) (cat : Catalog) (p : Checked) (name target : String) : Value := Id.run do
  let ns := "ViveProofs.Scheduling.Lexical.Host"
  match Lexical.Host.prepare p target with
  | .error why =>
    return object [("status",encode "unavailable"),("theorem",encode (ns ++ ".unavailable")),("firstUnsupported",encode why)]
  | .ok entry =>
    if let some front := src then
      let check := fun nominal => (Lexical.Host.check entry front.get name nominal).toOption.any (·.standard)
      if check false then return observed ns false
      if check true then return observed ns true
    if let .ok proof := layouts entry cat (ns ++ ".Layout") then return proof
    match layouts entry (Lexical.Host.Client.linked cat p) (ns ++ ".Client") with
    | .ok proof => return proof
    | .error why =>
      let .ok caller := Lexical.Host.Owned.read entry cat | return unsupported why
      let profile ← if caller.clean.isOk then pure ".Owned.observed_iff"
        else match caller.diagnose with
          | .ok _ => pure ".Owned.Diagnostic.observed_iff"
          | .error err => return unsupported err
      return object [("status",encode "proved"),("theorem",encode (ns ++ profile)),
        ("assumptions",encode ([] : List String)),("unrestricted",encode true)]

private def field (key : String) (entries : Array (String × Value)) :=
  if entries.isEmpty then [] else [(key,object entries.toList)]

private def rows (p : Checked) (owned : CheckedProc → Bool) (cat : Catalog)
    (src : Front := none) : List (String × Value) := Id.run do
  let mut tasks := #[]
  let mut hosts := #[]
  for q in p.procs do
    unless owned q && Typing.body q do continue
    let target := q.decl.name
    let .ok (some (.value row)) := cat target | continue
    if row.adapter?.isSome then continue
    let name := row.fn.decl.name.text
    if (checkedStatements row.fn).any (·.any (fun s => !(scopes s).isEmpty)) then
      let result := match src with
        | some root => task root.get p name target
        | none => task (.ok cat) p target target
      tasks := tasks.push (target,result)
    if !q.decl.isPrivate && q.decl.params.isEmpty then
      hosts := hosts.push (target,host src cat p name target)
  return field "sourceTasks" tasks ++ field "sourceHost" hosts

/-- Scope parents are identified by their authored body. The
    public host cohort consists of local, concrete public value
    declarations with a retained body. For a package, input.root
    names the owning identity. -/
def sourceTasks (input : Coverage.FileInput) : List (String × Value) :=
  let p := input.program
  let owned := fun (q : CheckedProc) => q.decl.origin == input.root
  match input.evidence with
  | .standalone (some source) =>
    let src := Thunk.mk fun _ => Vive.Compiler.Correspondence.Lexical.resolveFiles source.toFiles
    let cat := source.catalog p
    rows p owned cat (some src)
  | .standalone none => []
  | .client catalog => rows p owned catalog
  | .package units sources =>
    let here := fun (q : CheckedProc) => (q.decl.linkageOrigin.getD q.decl.origin).startsWith (input.root ++ "/")
    rows p here (packageCatalog sources p units)

end Census
