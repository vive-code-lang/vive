-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Packages
import Vive.Compiler.Correspondence.Sources.Physical
import ViveProofs.Parser.Layout.Retained.Files

/-! Package lookups select the first admitted image publishing the
    checked worker. A logical body comes from that image's direct
    snapshot at its original file and line. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Compiler.Package (Admitted)
open Vive.Core.Result (bind_ok toOption_ok)

def publisher (sources : List Admitted) (name : String) :=
  sources.find? fun a => a.product.image.members.any (·.signature.name == name)

private theorem first (names : Definitions) (layouts : Thunk (Vive.Core.Result Layouts)) (sources : List Admitted) (n : String) :
    ((publishers names layouts sources).lookup n).map Prod.fst =
      (publisher sources n).map (PackageSources.of names layouts) := by
  unfold publishers Vive.Analysis.Associations.ofList publisher
  induction sources with
  | nil => rfl
  | cons a input ih =>
    simp only [List.flatMap_cons,List.lookup_append,List.find?_cons]
    generalize a.product.image.members = ms
    induction ms with
    | nil => exact ih
    | cons m rest step =>
      simp only [List.map_cons,List.lookup_cons,List.any_cons,BEq.comm (a := n)]
      cases m.signature.name == n <;> simp [step]

private theorem published (hit : (publishers names layouts sources).lookup n = some (unit,header)) :
    ∃ a, publisher sources n = some a ∧ PackageSources.of names layouts a = unit := by
  have found := first names layouts sources n
  rw [hit] at found
  exact Option.map_eq_some.mp found.symm

/-- The first publishing image supplies both the header and its lexical scope. -/
theorem package_header (cert : Physical.Certificate ((packageCatalog sources p units).publisher q.decl.name) q) :
    ∃ a, publisher sources q.decl.name = some a ∧
      cert.source.environment = a.sources.lexical.getD q.decl.origin {} ∧
      ∃ m ∈ a.modules, ∃ d ∈ m.declarations, m.file = some q.decl.origin ∧
        d.header.location = q.decl.location ∧ ∃ worker,
          Physical.header d (Physical.claim a.sources q.decl.origin q.decl.location) = .ok worker ∧
          cert.source.declaration = {d with procedure := some worker} := by
  obtain ⟨ms,m,d,worker,read,mem,file,decl,site,parsed,attached⟩ := cert.site
  obtain ⟨_,scope,_⟩ := cert.scope
  generalize cert.source.environment = env at scope ⊢
  simp only [packageCatalog,Catalog.ofProgram] at scope read parsed
  split at scope
  · cases scope
  · rename_i unit header hit
    simp only [hit] at read parsed
    obtain ⟨a,picked,rfl⟩ := published hit
    change Except.ok a.modules = Except.ok ms at read
    obtain ⟨_,_,made⟩ := bind_ok scope
    exact ⟨a,picked,(congrArg Prod.fst (Except.ok.inj made)).symm,
      m,(Except.ok.inj read).symm ▸ mem,d,decl,file,site,worker,parsed,attached⟩

def PackageBody (a : Admitted) (file proc : String) (s : Frame.Source) :=
  ∃ text, a.sources.direct[file]? = some text ∧
    s.environment = (a.sources.lexical.getD file {}).forBody text.sites ∧ FromText text file proc s

private theorem package_read {lookup : SourceLookup}
    (ok : packageSource names (PackageSources.of names schemas a) proc lookup = .ok (some worker))
    (same : bare worker.source = bare s) : PackageBody a lookup.origin proc.name s := by
  unfold packageSource at ok
  dsimp only at ok
  split at ok
  · rename_i doc found
    obtain ⟨source,_,mem,made⟩ := document_source found
    rw [made] at ok
    exact ⟨source,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,payload ok same⟩
  · cases ok

/-- A split implementation binds the first publishing image's shared interface. -/
theorem package_implementation (cert : Physical.Certificate ((packageCatalog sources p units).publisher q.decl.name) q)
    (shared : Physical.sourceOf cert.source.declaration = .shared) :
    ∃ a sig, publisher sources q.decl.name = some a ∧
      Physical.claim a.sources q.decl.origin q.decl.location cert.source.declaration.words = some sig ∧
      sig.logical.map (·.consumed.names) = q.decl.takenInputs? := by
  obtain ⟨sig,hit,roles⟩ := cert.implementation shared
  generalize cert.source.declaration.words = words at hit ⊢
  simp only [packageCatalog,Catalog.ofProgram] at hit
  split at hit
  · cases hit
  · rename_i unit header found
    obtain ⟨a,picked,rfl⟩ := published found
    exact ⟨a,sig,picked,hit,roles⟩

section
open Vive Vive.Surface.Package Physical

private theorem guarded {b : Bool} {k : Option α} (ok : (do guard b; k) = some v) : b = true ∧ k = some v := by
  cases b with
  | false => cases ok
  | true => exact ⟨rfl,ok⟩

/-- The declaration occurs in the same module and is marked as an interface. -/
theorem interface_site (hit : interface? prepared owner name = some h) :
    ∃ (file : String) (snapshot : FramedText) (env : Source.FrameInterface) (defs : Source.FrameSource)
      (line : Nat) (p : Source.Procedure), prepared.direct[file]? = some snapshot ∧ snapshot.owner? = some owner ∧
      snapshot.bodyInputs? = some (env,defs) ∧ defs.interfaces.contains line ∧
      snapshot.headers[line]? = some h ∧ h.declaration.procedure = some p ∧ Source.Targets.name p.name = name := by
  unfold interface? at hit
  obtain ⟨⟨file,snap⟩,mem,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨owns,found⟩ := guarded found
  obtain ⟨⟨env,defs⟩,inputs,found⟩ := Option.bind_eq_some.mp found
  obtain ⟨⟨line,header⟩,seen,found⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨shared,found⟩ := guarded found
  obtain ⟨p,decl,found⟩ := Option.bind_eq_some.mp found
  obtain ⟨named,found⟩ := guarded found
  cases Option.some.inj found
  exact ⟨file,snap,env,defs,line,p,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,eq_of_beq owns,
    inputs,shared,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp seen,decl,eq_of_beq named⟩

/-- The captured line supplies the names used to relabel the interface. -/
theorem claim_site (made : claim prepared file site words = some sig) :
    ∃ text owner line impl row c origin bound p,
      prepared.direct[file]? = some text ∧ text.owner? = some owner ∧ text.headers[line]? = some impl ∧
      impl.instructions ∧
      (text.expansion.elim impl.declaration.header (·.locate impl.declaration.header)).location = site ∧
      LogicalSource.row? (Source.Rows.all text.text) line = some row ∧ Claim.read file row = .ok c ∧
      c.raw ∧ interface? prepared owner c.name = some origin ∧
      c.bind origin file ⟨row,impl.qualifier,impl.headers⟩ = .ok bound ∧
      bound.declaration.procedure = some p ∧
      bound.declaration.words.set 1 (Source.Targets.withName p.name c.name (text.names.declarationSymbol c.name)) = words ∧
      p.frame = sig := by
  unfold claim at made
  obtain ⟨text,doc,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨owner,owns,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨_,_,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨⟨line,impl⟩,picked,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨where_,made⟩ := guarded made
  obtain ⟨row,at_,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨c,read,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨raw,made⟩ := guarded made
  obtain ⟨origin,found,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨bound,bound_,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨p,proc,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨named,made⟩ := guarded made
  simp only [Bool.and_eq_true,beq_iff_eq] at where_
  have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some picked)
  exact ⟨text,owner,line,impl,row,c,origin,bound,p,doc,owns,hit,where_.1,where_.2,at_,
    toOption_ok.mp read,raw,found,toOption_ok.mp bound_,proc,eq_of_beq named,Option.some.inj made⟩
end

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_frame (ok : (packageCatalog sources p units).lookup n = .ok (some s)) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      (Synthetic s ∨ ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s) := by
  unfold packageCatalog at ok
  obtain ⟨q,member,rfl,r,cell,rfl⟩ := catalog_retained ok
  dsimp only at cell
  split at cell
  · rename_i unit header hit
    obtain ⟨a,first,rfl⟩ := published hit
    split at cell <;> try contradiction
    obtain ⟨_,_,cell⟩ := bind_ok cell
    obtain ⟨provider,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    split at cell
    · cases cell
    obtain ⟨_,_,cell⟩ := bind_ok cell
    obtain ⟨slices,_,cell⟩ := bind_ok cell
    rcases projection_origin cell with generated | ⟨proc,lookup,worker,name,same,origin,body⟩
    · exact ⟨q,member,rfl,a,first,.inl generated⟩
    exact ⟨q,member,rfl,a,first,.inr ⟨proc.name,name,origin ▸ package_read body same⟩⟩
  · cases cell

end ViveProofs.Parser.Layout.Retained
