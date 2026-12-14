-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Compiler.Correspondence.Sources.Readers
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Imports

/-! Find source in the admitted image that published the worker. An
    archive without retained source is an external boundary. -/
namespace Vive.Compiler.Correspondence
open Core

structure PackageSources where
  admitted : Package.Admitted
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

def PackageSources.of (layouts : Thunk (Result Layouts)) (a : Package.Admitted) : PackageSources :=
  let docs := indexDocuments a.sources.direct.toList fun file =>
    LogicalSource.prepare layouts (a.sources.lexical.getD file {}) file
  ⟨a,Thunk.mk fun _ => packageSlices a,docs⟩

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
  let layouts := deferredIndex fun _ => Catalog.frameLayouts p tables <|
    let headers := units.flatMap (·.headers)
    Analysis.withMembers headers.length (admitted.map (·.file)) fun known =>
      admitted ++ headers.filter fun m => !known m.file
  let packages := publishers (sources.map (PackageSources.of layouts))
  let scope := fun file name => do
    let some unit := packages.lookup name | throw "worker has no admitted source"
    return (unit.admitted.sources.lexical.getD file {},{(← layouts.get) with children := unit.children})
  Catalog.ofProgram p (tables := tables) (scope := scope) fun q => do
    let some unit := packages.lookup q.decl.name | return none
    if ← Catalog.declaredProvider layouts names p q then return none
    if Frame.providerForwarder p q then return none
    withProjection (← unit.children.get) q (packageSource names unit)

def packageSources (sources : List Package.Admitted) (p : Checked)
    (units : List Package.Unit := sources.map (·.product.image)) : Sources :=
  (packageCatalog sources p units).retained

end Vive.Compiler.Correspondence
