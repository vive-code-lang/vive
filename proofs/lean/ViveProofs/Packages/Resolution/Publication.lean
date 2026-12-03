-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Resolution.Source
import ViveProofs.Packages.Publication

/-! An archive publishes the exact delta of dispatch keys relative
    to its imports, including the receiver and associated types. -/
namespace ViveProofs.Packages.Resolution
open Vive.Core Vive.Compiler.Package

def Claimed (row : Option ProcedureBindings) : Binding → Prop
  | .tuple ts _ => (row.bind (·.targets.lookup ts)).isSome
  | .receiver ty _ => (row.bind (·.receivers.lookup ty)).isSome
  | .family name _ => (row.bind (·.families.lookup name)).isSome

private theorem fresh_line : Offered (freshImplementations old row) i ↔ Offered row i ∧ ¬ Claimed old i := by
  cases i <;> simp [Offered,Claimed,freshImplementations]

private theorem retained (val : Offered row i) (flag : Bool) :
    (flag || !row.targets.isEmpty || !row.receivers.isEmpty || !row.families.isEmpty) := by
  cases i <;> unfold Offered at val <;> dsimp only at val <;> simp [List.ne_nil_of_mem val]

theorem publish_iff : Published (publishMethods methods deps) n i ↔
    Published methods n i ∧ ¬Claimed (deps.lookup n) i := by
  constructor
  · rintro ⟨v,mem,entry⟩
    obtain ⟨⟨key,row⟩,pub,hit⟩ := List.mem_filterMap.mp mem
    dsimp only at hit
    split at hit
    · cases Option.some.inj hit
      obtain ⟨offered,open_⟩ := fresh_line.mp entry
      exact ⟨⟨row,pub,offered⟩,open_⟩
    · contradiction
  · rintro ⟨⟨row,m,offer⟩,open_⟩
    have use_ := fresh_line.mpr ⟨offer,open_⟩
    refine ⟨_,List.mem_filterMap.mpr ⟨(n,row),m,?_⟩,use_⟩
    dsimp only
    rw [if_pos (retained use_ _)]

private theorem unchanged (p : Program) (origins edits) :
    (admissionProgram p origins edits).records = p.records ∧ (admissionProgram p origins edits).bindings = p.bindings := by
  unfold admissionProgram
  split <;> exact ⟨rfl,rfl⟩

structure Contribution (modules : List Vive.Source.Module) (deps : Images) (img : Vive.Compiler.Package.Unit) where
  combined : Vive.Compiler.Package.Unit
  source : Vive.Frontend.SourceDeclarations
  lib : Admission.Imports
  bodies : Admission.BoundBodies
  merged : coalesce deps = .ok combined
  loaded : imported [combined] = .ok lib
  parsed : Vive.Frontend.packageDeclarations modules combined.headers = .ok (source,img.headers)
  checked : Provenance source.program lib.methods bodies
  emitted : img.methods = publishMethods bodies.methods lib.methods

theorem admitted (ran : admit identity modules deps previous origins hidden refine_ edits = .ok product) :
    Nonempty (Contribution modules deps product.image) := by
  obtain ⟨combined,merged_,run⟩ := Result.bind_ok ran
  obtain ⟨⟨source,headers⟩,parsed,run⟩ := Result.bind_ok run
  obtain ⟨lib,loaded,run⟩ := Result.bind_ok run
  obtain ⟨_,checked_,run⟩ := Result.bind_ok run
  obtain ⟨s,snapshot,eq⟩ := Publication.snapshot checked_
  rw [←eq] at run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  cases run
  obtain ⟨unit,_,ok,end_⟩ := Admission.prepared_output snapshot
  obtain ⟨b,_,facts,_,_,same⟩ := prepared ok
  have m : s.checked.methods = b.methods := by rw [←end_]; exact same
  have bs := unchanged source.program origins edits
  exact ⟨⟨combined,source,lib,b,merged_,loaded,by simpa using parsed,
    ⟨facts.records.trans bs.1,facts.bindings.trans bs.2,facts.scope,facts.authored,facts.rebased⟩,
    congrArg (publishMethods · lib.methods) m⟩⟩

namespace Contribution
variable (c : Contribution modules deps img)
include c

theorem imported_unique : c.lib.methods.Unique := by
  obtain ⟨_,merged_,done⟩ := Result.bind_ok c.loaded
  have same := congrArg Admission.Imports.methods (Except.ok.inj done)
  rw [←same]
  exact mergeMethods_unique merged_

theorem received : Published c.lib.methods n i ↔ ∃ dep ∈ deps, Published dep.methods n i := by
  rw [Catalog.before c.imported_unique,(imported_catalog c.merged c.loaded).values]
  exact from_image

theorem issued : Published img.methods n item ↔
    (∃ key i, (Derived c.source.program c.bodies.sourceScope c.source.program.bindings key i ∨
      ∃ dep ∈ deps, Published dep.methods key i) ∧
      relocate c.bodies key = n ∧ i.rename (relocate c.bodies) = item) ∧ ¬Claimed (c.lib.methods.lookup n) item := by
  rw [c.emitted,publish_iff,c.checked.choices c.imported_unique]
  simp only [c.received]

end Contribution
end ViveProofs.Packages.Resolution
