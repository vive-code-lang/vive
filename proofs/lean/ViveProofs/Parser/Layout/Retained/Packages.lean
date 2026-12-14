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
open Vive.Core.Result (bind_ok)

/-- An image can supply worker declarations without carrying source.
    A physical header certificate must come from an admitted module. -/
theorem package_header (cert : Physical.Certificate (packageCatalog sources p units) q) :
    ∃ a ∈ sources, ∃ m ∈ a.modules, ∃ d ∈ m.declarations, m.file = some q.decl.origin ∧
      d.header.location = q.decl.location ∧ ∃ worker,
      Physical.header d ((packageCatalog sources p units).implementation q.decl) = .ok worker := by
  obtain ⟨ms,m,d,worker,read,mem,file,decl,site,parsed,_⟩ := cert.retained
  change Except.ok (sources.flatMap Admitted.modules) = Except.ok ms at read
  rw [← Except.ok.inj read,List.mem_flatMap] at mem
  obtain ⟨a,admitted,captured⟩ := mem
  exact ⟨a,admitted,m,captured,d,decl,file,site,worker,parsed⟩

def PackageBody (a : Admitted) (file proc : String) (s : Frame.Source) :=
  ∃ text, a.sources.direct[file]? = some text ∧
    s.environment = (a.sources.lexical.getD file {}).forBody text.sites ∧ FromText text file proc s

private theorem package_read {lookup : SourceLookup}
    (ok : packageSource names (PackageSources.of schemas a) proc lookup = .ok (some worker))
    (same : bare worker.source = bare s) : PackageBody a lookup.origin proc.name s := by
  unfold packageSource at ok
  dsimp only at ok
  split at ok
  · rename_i doc found
    obtain ⟨source,_,mem,made⟩ := document_source found
    rw [made] at ok
    exact ⟨source,Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem,payload ok same⟩
  · cases ok

def publisher (sources : List Admitted) (name : String) :=
  sources.find? fun a => a.product.image.members.any (·.signature.name == name)

/-- A split implementation binds the first publishing image's shared interface. -/
theorem package_implementation (cert : Physical.Certificate (packageCatalog sources p units) q)
    (shared : cert.source.declaration.words = ["proc",name] ∨ cert.source.declaration.words = ["proc",name,"cold"]) :
    ∃ a sig, publisher sources q.decl.name = some a ∧ Physical.claim a.sources q.decl.origin q.decl.location name = some sig ∧
      sig.logical.map (·.consumed.names) = q.decl.takenInputs? := by
  obtain ⟨sig,hit,roles⟩ := cert.implementation shared
  simp only [packageCatalog,Catalog.ofProgram] at hit
  obtain ⟨unit,found,ready⟩ := Option.bind_eq_some.mp hit
  rw [List.find?_map] at found
  obtain ⟨a,picked,rfl⟩ := Option.map_eq_some.mp found
  exact ⟨a,sig,picked,ready,roles⟩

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

/-- Binding preserves the procedure and relabels its frame. -/
theorem claim_relabels {origin bound : Surface.Frame.Logical.Header} {c : Claim}
    (decl : origin.declaration.procedure = some original) (used : c.bind origin file line = .ok bound) :
    ∃ rename, bound.declaration.procedure = some {original with frame := original.frame.relabel rename} := by
  unfold Claim.bind at used
  simp only [decl] at used
  split at used <;> try contradiction
  simp only [pure_bind] at used
  obtain ⟨names,_,ready⟩ := bind_ok used
  obtain ⟨_,_,ready⟩ := bind_ok ready
  rw [← Except.ok.inj ready]
  exact ⟨fun n => names.getD n n,rfl⟩

private theorem accepted {r : Except String α} (ok : r.toOption = some a) : r = .ok a := by cases r <;> cases ok; rfl

/-- The captured line supplies the names used to relabel the interface. -/
theorem claim_site (made : claim prepared file site name = some sig) :
    ∃ text owner line impl row c origin bound p,
      prepared.direct[file]? = some text ∧ text.owner? = some owner ∧ text.headers[line]? = some impl ∧
      impl.instructions ∧ impl.declaration.header.location = site ∧
      LogicalSource.row? (Source.Rows.all text.text) line = some row ∧ Claim.read file row = .ok c ∧
      c.raw ∧ interface? prepared owner c.name = some origin ∧ c.bind origin file line = .ok bound ∧
      bound.declaration.procedure = some p ∧ Source.Targets.withName p.name c.name (text.names.declarationSymbol c.name) = name ∧
      p.frame = sig := by
  unfold claim at made
  obtain ⟨text,doc,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨owner,owns,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨⟨line,impl⟩,picked,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨row,at_,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨c,read,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨raw,made⟩ := guarded made
  obtain ⟨origin,found,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨bound,bound_,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨p,proc,made⟩ := Option.bind_eq_some.mp made
  obtain ⟨named,made⟩ := guarded made
  have where_ := List.find?_some picked
  simp only [Bool.and_eq_true,beq_iff_eq] at where_
  have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some picked)
  exact ⟨text,owner,line,impl,row,c,origin,bound,p,doc,owns,hit,where_.1,where_.2,at_,
    accepted read,raw,found,accepted bound_,proc,eq_of_beq named,Option.some.inj made⟩
end

/-- Its type scope is the admitted publisher's view of the defining file. -/
theorem package_scope (cert : Physical.Certificate (packageCatalog sources p units) q) :
    ∃ a, publisher sources q.decl.name = some a ∧
      cert.source.environment = a.sources.lexical.getD q.decl.origin {} := by
  obtain ⟨_,lookup,_⟩ := cert.scope
  simp only [packageCatalog,Catalog.ofProgram] at lookup
  split at lookup
  · rename_i unit published
    rw [List.find?_map] at published
    obtain ⟨a,first,rfl⟩ := Option.map_eq_some.mp published
    obtain ⟨_,_,made⟩ := bind_ok lookup
    exact ⟨a,first,(congrArg Prod.fst (Except.ok.inj made)).symm⟩
  · cases lookup

/-- The retained file belongs to the first matching admitted image.
    Projections are traced to their original worker names. -/
theorem package_frame (ok : (packageCatalog sources p units).lookup n = .ok (some s)) :
    ∃ q ∈ p.procs, q.decl.name = n ∧ ∃ a, publisher sources n = some a ∧
      (Synthetic s ∨ ∃ proc, Requested n s proc ∧ PackageBody a q.decl.origin proc s) := by
  unfold packageCatalog at ok
  obtain ⟨q,member,rfl,r,cell,rfl⟩ := catalog_retained ok
  dsimp only at cell
  split at cell
  · rename_i unit published
    rw [List.find?_map] at published
    obtain ⟨a,first,rfl⟩ := Option.map_eq_some.mp published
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
