-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.IssuedProjection
import Vive.Core.HostOwned

/-! Once the compiler has admitted a set of source modules, every runtime
    body in any selected graph meets the independent typing judgment
    for every preservation plan inferred by the compiler. -/
namespace ViveProofs.Typing.Producer.IssuedProjection

open Vive.Core Vive.Core.Typing

def KeepsProcedures (configure : Program → Result Program) :=
  ∀ {p raw}, configure p = .ok raw → raw.procs = p.procs

theorem plain : KeepsProcedures pure := fun h => by cases h; rfl

theorem grants (metadata : String) : KeepsProcedures (HostOwned.bindMetadata metadata) := by
  intro p raw h
  unfold HostOwned.bindMetadata at h
  obtain ⟨_,_,h⟩ := Result.bind_ok h
  unfold HostOwned.bind at h
  dsimp only at h
  split at h
  · simp only [pure_bind] at h
    obtain ⟨_,_,h⟩ := Result.bind_ok h
    cases h; rfl
  contradiction

theorem configured (metadata : Option String) : KeepsProcedures (metadata.elim pure HostOwned.bindMetadata) := by
  cases metadata
  · exact plain
  · exact grants _

def Typed (g : Checked) (root : String) := (∃ n, WellTyped g root n) ∧ (certify g root).isOk

def SelectionsTyped (p : Checked) :=
  ∀ {roots g named}, p.specializeRoots roots = .ok (g,named) →
    ∀ {name q}, g.findProc? name = some q → body q → Typed g name

theorem SelectionsTyped.prepared (proof : SelectionsTyped p) (picked : p.prepareRoots root = .ok (g,named))
    (entry : g.findProc? root = some q) (impl : body q) : Typed g root := by
  rw [Surface.RootSelection.cached_eq] at picked
  exact proof ((Surface.RootSelection.singleton_iff p root).mpr picked) entry impl

def CompilerLaw :=
  ∀ {modules cfg p}, KeepsProcedures cfg → Vive.Compiler.check modules cfg = .ok p → SelectionsTyped p

theorem compiler (library : Templates.Library) : CompilerLaw := by
  intro modules cfg p keep read roots g named picked name q hit impl
  obtain ⟨source,decl,run⟩ := Result.bind_ok read
  obtain ⟨raw,set,run⟩ := Result.bind_ok run
  have same := keep set
  have cb := Protocol.Callback.modules decl
  have hdr := Protocol.Callback.Claim.modules (claim:=.authored) decl
  have parsed := Packages.Resolution.Roles.declarations decl
  unfold Packages.Codec.Issued.Parsed at parsed
  rw [←same] at cb hdr parsed
  have roles : Packages.Resolution.Roles.CheckedForms p := fun _ mem => Packages.Resolution.Roles.checked parsed run mem
  have meta := Protocol.Callback.Lexical.checked run cb hdr
  exact specialized library run cb picked (Inputs.ofLexical meta roles) hit impl

theorem CompilerLaw.files (ok : CompilerLaw) (cfg : KeepsProcedures configure)
    (loaded : Vive.Compiler.fromFiles fs configure = .ok p) : SelectionsTyped p := by
  obtain ⟨_,_,run⟩ := Result.bind_ok loaded
  exact ok cfg run

/-- Check the embedded template headers once to obtain the quantified
    compiler guarantee for all subsequent module selections. -/
def certifyCompiler : Result (PLift CompilerLaw) :=
  Templates.read.map fun t => ⟨compiler t.down⟩

end ViveProofs.Typing.Producer.IssuedProjection

