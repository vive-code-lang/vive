-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Imports
import Vive.Surface.Package.Implementations

/-! Find source in the admitted image that published the worker. An
    archive without retained source is an external boundary. -/
namespace Vive.Compiler.Correspondence
open Core

structure PackageSources where
  admitted : Package.Admitted
  owner : Publisher
  children : Thunk (Result Slices.Index)
  documents : Std.HashMap String (Thunk LogicalSource.Document)

def packageSource (names : Definitions) (unit : PackageSources)
    (target : Proc) (lookup : SourceLookup) : Result (Option Recorded) := do
  let some doc := unit.documents[lookup.origin]? | return none
  let doc := doc.get
  let lookup := match lookup with
    | .member c => SourceLookup.member {c with owner := doc.snapshot.owner? <|> c.owner}
    | worker => worker
  LogicalSource.find doc target (lookup.resolve names doc)

private def packageSlices (a : Package.Admitted) : Result Slices.Index := do
  let some (identity,deps) := a.sliceImports? | return {}
  let imports ← Package.coalesce deps
  let (decls,_) ← Frontend.packageDeclarations a.modules imports.headers
  Slices.index decls.program (imports.members.map (·.signature)) imports.slices identity a.sources.templateFiles

namespace Physical
open Surface.Package

/-- Only pending declarations in the same module can provide a frame. -/
def interface? (prepared : Prepared) (owner name : String) : Option Surface.Frame.Logical.Header :=
  prepared.direct.toList.findSome? fun (_,text) => do
    guard (text.owner? == some owner)
    let (_,decls) ← text.bodyInputs?
    text.headers.toList.findSome? fun (line,h) => do
      guard (decls.interfaces.contains line)
      let p ← h.declaration.procedure
      guard (Source.Targets.name p.name == name)
      return h

/-- Re-read the implementation's slot names and bind them to the declaration.
    The admitted instruction rows carry a linked name but no explicit signature. -/
def claim (prepared : Prepared) (file site : String) (words : List String) : Option Source.Signature := do
  let text ← prepared.direct[file]?
  let owner ← text.owner?
  let worker ← words[1]?
  let resolve := some ∘ text.names.declarationSymbol
  let (line,impl) ← text.headers.toList.find? (LogicalSource.targets resolve (Source.Targets.name worker))
  let hdr := impl.declaration.header
  guard (impl.instructions && (text.expansion.elim hdr (·.locate hdr)).location == site)
  let row ← LogicalSource.row? (Source.Rows.all text.text) line
  let claim ← (Claim.read file row).toOption
  guard claim.raw
  let origin ← interface? prepared owner claim.name
  let h ← (claim.bind origin file ⟨row,impl.qualifier,impl.headers⟩).toOption
  let p ← h.declaration.procedure
  let target := Source.Targets.withName p.name claim.name (text.names.declarationSymbol claim.name)
  guard (h.declaration.words.set 1 target == words)
  return p.frame

end Physical

def PackageSources.of (names : Definitions) (layouts : Thunk (Result Layouts)) (a : Package.Admitted) : PackageSources :=
  let children := Thunk.mk fun _ => packageSlices a
  let lexical := fun file => a.sources.lexical.getD file {}
  let docs := indexDocuments a.sources.direct.toList fun file =>
    LogicalSource.prepare layouts (lexical file) file
  let owner : Publisher := {
    tables := {names,modules := Thunk.pure (.ok a.modules)}
    scope := fun file => do return (lexical file, {(← layouts.get) with children})
    implementation := fun q => Physical.claim a.sources q.origin q.location
    captured := a.sources.lexical.contains }
  ⟨a,owner,children,docs⟩

/-- Each symbol selects the first publishing image and its linked header. -/
def publishers (names : Definitions) (layouts : Thunk (Result Layouts)) (sources : List Package.Admitted) :
    Analysis.Associations String (PackageSources × Proc) :=
  .ofList <| sources.flatMap fun a =>
    let unit := PackageSources.of names layouts a
    a.product.image.members.map fun member => (member.signature.name,unit,member.signature)

def packageCatalog (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Catalog :=
  let names := Definitions.index p
  let admitted := sources.flatMap (·.modules)
  let tables : Tables.Pool := {names,modules := Thunk.pure (.ok admitted)}
  let layouts := deferredIndex fun _ => Catalog.frameLayouts p tables <|
    let headers := units.flatMap (·.headers)
    Analysis.withMembers headers.length (admitted.map (·.file)) fun known =>
      admitted ++ headers.filter fun m => !known m.file
  let packages := publishers names layouts sources
  let publisher := fun name => match packages.lookup name with
    | none => ({} : Publisher)
    | some (unit,_) => unit.owner
  Catalog.ofProgram p (publisher := publisher) fun q => do
    let some (unit,header) := packages.lookup q.decl.name | return none
    unless header.origin == q.decl.origin && header.location == q.decl.location do
      throw "the retained declaration and the linked worker have different source sites"
    if ← Catalog.declaredProvider layouts names p q then return none
    if Frame.providerForwarder p q then return none
    withProjection (← unit.children.get) q (packageSource names unit)

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

end Vive.Compiler.Correspondence
