-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Nominal.Names
import ViveProofs.Inference.Package.Nominal.Types
import ViveProofs.Inference.Package.Nominal.Roots
import ViveProofs.Effects.Package.Emission

/-! The package consumer sees exactly the reachable type declarations
    of the provider and the identities chosen for their qualifiers.
    The producer's loans and carrier updates preserve this result. -/
namespace ViveProofs.Inference.Package.Nominal
open Vive.Surface Vive.Surface.Package

open Effects.Package
open Json (field?)

structure Snapshot (s : Scope) (m out : Interface) : Prop where
  name : out.name = m.name
  package : out.package = m.package
  declarations : ∀ (k : String) g, out.types[k]? = some g ↔ ∃ d, m.types[k]? = some d ∧ Needs m k ∧ g = replica k d
  owners : ∀ (q v : String), out.typeBindings[q]? = some v ↔ Used m q ∧ (s.binding? m q).toOption.map Interface.origin = some v

theorem snapshot (load : Interface.fromApi (Emission.view s env m).api = .ok out) : Snapshot s m out := by
  obtain ⟨name,pkg⟩ := Transport.imported_address load
  refine ⟨name,pkg,?_,?_⟩
  · intro k g; rw [type_iff load,needs_view]; rfl
  intro q v
  have read : Interface.fromApi ((Emission.base env m).publish s) = .ok out := load
  have used : Used (Emission.base env m) = Used m := used_view s env m
  rw [owners read,used]
  rfl

theorem Snapshot.origin (copy : Snapshot s m out) : out.origin = m.origin := by
  simp [Interface.origin,copy.name,copy.package]

theorem Snapshot.public (copy : Snapshot s m out) (k : String) (g : Decl) :
    out.types[k]? = some g ∧ g.isPublic ↔ ∃ d, m.types[k]? = some d ∧ d.isPublic ∧ g = replica k d := by
  rw [copy.declarations]
  constructor
  · rintro ⟨⟨_,hit,_,rfl⟩,pub⟩; exact ⟨_,hit,pub,rfl⟩
  · rintro ⟨_,hit,pub,rfl⟩; exact ⟨⟨_,hit,needs_public hit pub,rfl⟩,pub⟩

theorem Snapshot.local (copy : Snapshot s m out) (need : Needs m k) :
    out.types[k]? = m.types[k]?.map (replica k) := by
  apply Option.ext
  intro d
  change _ = some d ↔ _ = some d
  rw [copy.declarations]
  simp only [need,true_and,Option.map_eq_some',eq_comm (a := d)]

theorem Snapshot.binding (copy : Snapshot s m out) (used : Used m q)
    (found : s.binding? m q = .ok owner) (target : Scope) :
    (target.binding? out q).toOption = target.modules[q]?.or target.modules[owner.origin]? := by
  have pin := (copy.owners q owner.origin).mpr ⟨used,by rw [found]; rfl⟩
  unfold Scope.binding?
  cases h : target.modules[q]? <;> simp [h,pin,pure,Except.pure,Except.toOption]
  cases target.modules[owner.origin]? <;> rfl

theorem Snapshot.rebind (copy : Snapshot s m out) (used : Used m q)
    (found : s.binding? m q = .ok owner) (valid : Coherent t)
    (qual : '/' ∉ q.toList ∨ q = owner.origin) :
    (t.binding? out q).toOption = t.modules[owner.origin]? := by
  rw [copy.binding used found]
  rcases qual with clean|rfl
  · cases got : t.modules[q]? with
    | none => rfl
    | some owner' =>
      rw [valid.origin _ _ got] at clean
      simp [Interface.origin] at clean
  · cases t.modules[owner.origin]? <;> rfl

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem received (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t out) (mem : m ∈ i.modules)
    (send : field? out.logical m.origin = some doc) (load : Interface.fromApi doc = .ok restored) :
    Snapshot i.scope m restored := by
  rw [run.logical,Preparation.Stages.published,Emission.sent mem (Emission.owned cap.exported.2.1.loaded mem)] at send
  cases Option.some.inj send
  exact snapshot load

/-- The routes through the shared header and each source file all
    contribute their declarations at the same nominal key. -/
theorem source_reload (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t out) (mem : m ∈ i.modules)
    (send : field? out.logical m.origin = some doc) (load : Interface.fromApi doc = .ok restored) :
    ∃ b ∈ trace.bundles, b.spec.name = restored.name ∧ ∀ (n : String) g,
      restored.types[n]? = some g ↔ Needs m n ∧ ∃ body u, Manifest.From b body u ∧ ∃ d ∈ u.declarations,
        Catalog.nominal d.value ∧ d.name.text = n ∧ g = replica n d := by
  obtain ⟨b,src,id_,parsed⟩ := sources cap mem
  have copy := received cap run mem send load
  refine ⟨b,src,id_.trans copy.name.symm,?_⟩
  intro n g
  rw [copy.declarations]
  constructor
  · rintro ⟨d,decl,need,rfl⟩
    obtain ⟨key,data,body,u,from_,found⟩ := (parsed n d).mp decl
    exact ⟨need,body,u,from_,d,found,data,key,rfl⟩
  · rintro ⟨need,body,u,from_,d,found,data,key,rfl⟩
    exact ⟨d,(parsed n d).mpr ⟨key,data,body,u,from_,found⟩,need,rfl⟩

theorem input_snapshot (acquire : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (check : prepare i provider retain deps = .ok out) (mem : m ∈ i.modules) :
    ∃ doc, field? out.logical m.origin = some doc ∧ ∀ restored, Interface.fromApi doc = .ok restored →
      Snapshot i.scope m restored := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files acquire
  obtain ⟨t,run⟩ := Preparation.stages check
  refine ⟨(Emission.view i.scope t.checked.env m).api,?_,fun _ load => snapshot load⟩
  rw [run.logical]
  exact Emission.sent mem (Emission.owned cap.exported.2.1.loaded mem)

end ViveProofs.Inference.Package.Nominal
