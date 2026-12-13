-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Imports

/-! Find source in the admitted image that published the worker. An
    archive without retained source is an external boundary. -/
namespace Vive.Compiler.Correspondence
open Core

open Catalog (declaredProvider frameLayouts missing)

private def packageValues (index : Surface.Package.SourceIndex) (resolve : String → Option String) :=
  let checked : Surface.CheckedModule := {types := index.types,functions := index.functions}
  ValueSources.of ⟨#[],checked,index.providers,index.ownership⟩ index.layouts resolve

def inModule (resolve : String → Option String) (ctx : Surface.Package.Names) (name : String) : Option String := do
  let target ← (ctx.resolve ((Surface.Site.atPosition 0 0).token name)).toOption
  resolve target.text

structure FrameInput where
  origin : String
  names : Surface.Package.Names
  environment : Source.FrameInterface
  entries : Thunk FrameEntries

/-- Keep file resolution errors at their place in the authored inventory. -/
def packageFrames (src : Surface.Package.Prepared) (index : Surface.Package.SourceIndex) : List (Result FrameInput) :=
  index.units.toList.filterMap fun file => do
    let unit ← file.framed
    let info ← src.infos.find? (·.disk == file.disk)
    return do
      let ctx ← info.names src.scope
      let origin := ctx.owner.package ++ "/" ++ file.disk
      return {origin,names := {ctx with privateNames := src.privateNames.getD file.disk {}},
              environment := src.lexical.getD origin {},entries := Thunk.mk fun _ => FrameEntries.of unit}

def packageReaders (names : Definitions) (layouts : Thunk (Result Layouts)) (a : Package.Admitted)
    (index : Surface.Package.SourceIndex) : Readers :=
  let inputs := Analysis.NameIndex.firstResult (some ∘ FrameInput.origin) (packageFrames a.sources index)
  Readers.of a.product.image.members (·.signature) fun lookup =>
    let resolve := lookup.resolve names
    let values := packageValues index resolve
    let framed := deferredIndex fun _ => (inputs.get lookup.origin).map fun unit? =>
      unit?.map fun unit =>
        frameSource layouts unit.environment unit.entries.get unit.origin unit.names.typeNames (inModule resolve unit.names)
    ⟨fun target => do
      if let some c := values.lookup target.name then return some (.value c)
      let some reader ← framed.get | return none
      let some body ← reader.read target | missing
      return some body⟩

structure PackageSources where
  admitted : Package.Admitted
  children : Thunk (Result Slices.Index)
  documents : Std.HashMap String (Thunk LogicalSource.Document)
  readers? : Option Readers

def packageSource (names : Definitions) (unit : PackageSources)
    (target : Proc) (lookup : SourceLookup) : Result (Option Authored) := do
  if let some doc := unit.documents[lookup.origin]? then
    let doc := doc.get
    let resolve := lookup.resolve names
    let key := doc.snapshot.owner?.elim resolve (inModule resolve)
    return ← LogicalSource.find doc target (key ∘ doc.snapshot.names.symbol)
  let some readers := unit.readers? | return none
  (readers.get lookup).read target

private def packageSlices (a : Package.Admitted) : Result Slices.Index := do
  let some (identity,deps) := a.sliceImports? | return {}
  let imports ← Package.coalesce deps
  let (decls,_) ← Frontend.packageDeclarations a.modules imports.headers
  Slices.index decls.program (imports.members.map (·.signature)) imports.slices identity

def PackageSources.of (names : Definitions) (layouts : Thunk (Result Layouts)) (a : Package.Admitted) : PackageSources :=
  let docs := indexDocuments a.sources.direct.toList fun file =>
    LogicalSource.prepare layouts (a.sources.lexical.getD file {}) file
  ⟨a,Thunk.mk fun _ => packageSlices a,docs,a.sources.index?.map (packageReaders names layouts a)⟩

/-- Look up the first admitted image that publishes a worker. -/
private abbrev publishers (packages : List PackageSources) : Analysis.Associations String PackageSources :=
  ⟨fun name => packages.find? fun unit => unit.admitted.product.image.members.any (·.signature.name == name)⟩

/-- Capture the table in the catalog. A function-valued lookup can
    rebuild the index inside each worker's delayed read. -/
@[inline] private def indexedPublishers (packages : List PackageSources) : Analysis.Associations String PackageSources :=
  let slots := Analysis.Associations.table <| packages.flatMap fun unit =>
    unit.admitted.product.image.members.map fun m => (m.signature.name,unit)
  ⟨fun n => slots[n]?⟩

@[csimp] private theorem publishers_eq : publishers = indexedPublishers := by
  funext packages
  unfold publishers indexedPublishers
  congr 1
  funext n
  rw [Analysis.Associations.lookup_table]
  induction packages with
  | nil => rfl
  | cons unit rest ih =>
    simp only [List.find?_cons,List.flatMap_cons,List.lookup_append,←ih]
    generalize unit.admitted.product.image.members = ms
    induction ms with
    | nil => rfl
    | cons m ms step =>
      simp only [List.map_cons,List.lookup_cons,List.any_cons,BEq.comm (a := n)]
      cases m.signature.name == n <;> simp [step]

def packageCatalog (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Catalog :=
  let names := Definitions.index p
  let admitted := sources.flatMap (·.modules)
  let tables : Tables.Pool := {names,modules := Thunk.pure (.ok admitted)}
  let layouts := Thunk.mk fun _ => frameLayouts p tables <|
    let headers := units.flatMap (·.headers)
    Analysis.withMembers headers.length (admitted.map (·.file)) fun known =>
      admitted ++ headers.filter fun m => !known m.file
  let packages := publishers (sources.map (PackageSources.of names layouts))
  Catalog.ofProgram p (tables := tables) fun q => do
    let some unit := packages.lookup q.decl.name | return none
    if ← declaredProvider layouts names p q then return none
    if Frame.providerForwarder p q then return none
    withProjection (← unit.children.get) q (packageSource names unit)

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

end Vive.Compiler.Correspondence
