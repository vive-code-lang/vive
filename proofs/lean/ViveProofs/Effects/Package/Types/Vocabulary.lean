-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Labels
import ViveProofs.Inference.Package.Nominal.Transfer

/-! The source grammar requires a simple nominal declaration name,
    and reserves Bool even in a mixed module. Both properties hold
    for each type table acquired or published from source. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open ViveProofs.Parser.Declarations (Distinct declaredNames namesOf parseModule_distinct)
open ViveProofs.Parser.Modules (readModuleParts_iff)
open Std (HashMap)

theorem parsed_distinct (run : Manifest.Read body file path text u) : Distinct u.declarations.toList := by
  cases body
  · exact parseModule_distinct run
  rcases run with ordinary | ⟨frame,mixed⟩
  · exact parseModule_distinct ordinary
  have all_ {parts} (read : readModuleParts file text (some path) .implementation = .ok parts) :
      Distinct parts.values.declarations.toList := by
    cases readModuleParts_iff.mp read with
    | explicit_ => simp [ViveProofs.Parser.Modules.interfaceOf,Distinct,declaredNames]
    | paired _ _ form => exact form.distinct
  exact all_ mixed

def Vocabulary (m : Interface) := ∀ k ∈ m.types, Symbols.Simple k ∧ k ≠ "Bool"

def FromSources (docs : List Lean.Json) := ∀ j ∈ docs, ∀ m, Interface.fromApi j = .ok m → Vocabulary m

def Tables (s : Scope) := ∀ m, Known s m → Catalog.TypeKeys m ∧ Vocabulary m

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {trace : Manifest.Trace M}

theorem declared_labels (h : Manifest.Admitted o r b) : Vocabulary b.catalog := by
  intro k in_
  obtain ⟨name,nom,_,u,src,hit⟩ := (h.type_iff _ _).mp (HashMap.getElem?_eq_some_getElem (h' := in_))
  obtain ⟨_,_,_,_,read⟩ := h.read src
  have label : k ∈ namesOf b.catalog.types[k] := by
    cases val : b.catalog.types[k].value <;> simp [namesOf,Vive.Surface.Parser.entries,val,name]
    all_goals simp [Catalog.nominal,val] at nom
  have any_ : k ∈ declaredNames u.declarations.toList := List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr hit,label⟩
  exact ⟨read.labels _ hit _ label,fun eq => (List.nodup_cons.mp (parsed_distinct read)).1 (eq ▸ any_)⟩

theorem vocabulary (cap : Manifest.Captured o pkg ordinary specs docs trace i) (mem : m ∈ i.modules) : Vocabulary m := by
  obtain ⟨b,src,closed⟩ := cap.public_source mem
  unfold Vocabulary
  rw [closed.header]
  exact declared_labels (cap.catalog.admitted _ src)

theorem tables (cap : Manifest.Captured o pkg ordinary specs docs trace i) (imports : FromSources docs) : Tables trace.scope := by
  intro m known
  refine ⟨Inference.Package.Nominal.raw_keys cap known,?_⟩
  rcases cap.known known with ⟨b,src,rfl⟩|⟨j,send,load⟩
  · exact declared_labels (cap.catalog.admitted _ src)
  · exact imports _ send _ load

theorem archived_names (h : Inference.Package.Nominal.Snapshot s m recv) (names : Vocabulary m) : Vocabulary recv := by
  intro k owns
  obtain ⟨_,hit,_⟩ := (h.declarations _ _).mp (HashMap.getElem?_eq_some_getElem (h' := owns))
  exact names _ (by simp [HashMap.mem_iff_contains,HashMap.contains_eq_isSome_getElem?,hit])

theorem published_names (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (check : prepare i provider retain deps = .ok out) (mem : m ∈ i.modules)
    (send : ViveProofs.Json.field? out.logical m.origin = some doc) (load : Interface.fromApi doc = .ok recv) : Vocabulary recv := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨_,run⟩ := Preparation.stages check
  exact archived_names (Inference.Package.Nominal.received cap run mem send load) (vocabulary cap mem)

inductive SourceHeader : Lean.Json → Prop where
  | issued (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (check : prepare i provider retain deps = .ok out) (mem : m ∈ i.modules)
    (send : ViveProofs.Json.field? out.logical m.origin = some doc) : SourceHeader doc

theorem from_sources (source : ∀ j ∈ docs, SourceHeader j) : FromSources docs := by
  intro j mem recv load
  cases source j mem with
  | issued read check own send => exact published_names read check own send load

end ViveProofs.Effects.Package.Types
