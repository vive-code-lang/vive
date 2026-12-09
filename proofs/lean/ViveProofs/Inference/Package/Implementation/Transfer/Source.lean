-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Query
import ViveProofs.Effects.Package.Claims

/-! From a monomorphic public Surface declaration in a loaded
    header or body to the ABI environment and the compact query.
    The declaration can have a separately renamed implementation.
    Its expected nominal contract is resolved in the original scope. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open ViveProofs.Effects.Package
open Manifest (Bundle From Observation Captured)

structure Describes (b : Bundle) (d : Decl) (f : FunctionDecl) : Prop where
  source : ∃ role u, From b role u ∧ d ∈ u.declarations
  decl : d.value = .function f
  public : d.isPublic
  ordinary : f.typeParameters = #[]
  direct : ¬Collection.alias f

def Delivered (i : Inputs) (env : TypeEnv) (doc : Lean.Json) (pkg : String) (b : Bundle) (d : Decl) (fn : FunctionDecl) :=
  ∃ r, fn.result = some r ∧ Collection.Typed fn ∧ ∃ m ∈ i.modules, m.package = pkg ∧ m.name = b.spec.name ∧
    ∃ sig actual, Offered i.scope env doc m d.name.text (Collection.header d fn r) sig actual

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

theorem delivered (h : Describes b d fn) (cap : Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t out) (mem : b ∈ trace.bundles) :
    Delivered i t.checked.env out.logical pkg b d fn := by
  obtain ⟨role,u,source,member⟩ := h.source
  have unit := (cap.catalog.admitted _ mem).includes source
  have chosen : Collection.concrete role d fn := by simp [Collection.concrete,h.public,h.ordinary]
  obtain ⟨r,ret,typed,_,value⟩ := unit.authored member h.decl chosen h.direct
  have sig : b.catalog.members[d.name.text]? = some (Collection.header d fn r) := congrArg Prod.fst value
  obtain ⟨m,found,package,name,close,_⟩ := cap.module_ mem
  have entry := (close.member _ _).mpr (.member sig)
  exact ⟨r,ret,typed,m,found,package,name,offered cap run found entry h.public⟩

/-- The public contract belongs to the original acquired source files.
    It supplies the exact ordered nominal signature used for layout,
    the source's header for archive reload and the visible query row. -/
theorem input_declarations (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs options overlay) inputs)
    (ok : prepare inputs provider retain deps = .ok out) :
    ∃ trace t, Manifest.Opened Manifest.runtime dir pkg specs options overlay trace.access {} trace.deps ∧
      Captured Manifest.runtime pkg ordinary specs docs trace inputs ∧ Preparation.Run inputs provider retain deps t out ∧
      ∀ b ∈ trace.bundles, ∀ d fn, Describes b d fn → Delivered inputs t.checked.env out.logical pkg b d fn := by
  obtain ⟨trace,opened,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨trace,t,opened,cap,run,fun _ mem _ _ h => delivered h cap run mem⟩

theorem Delivered.query (decl : Delivered i env logical pkg b d fn) (pub : d.isPublic)
    (pick_ : request = none ∨ request = some (b.spec.name ++ "." ++ d.name.text))
    (ok : callableSignatures pkg logical request = .ok output) :
    ∃ r, fn.result = some r ∧ ∃ m ∈ i.modules, m.package = pkg ∧ m.name = b.spec.name ∧
      ∃ sig actual, Offered i.scope env logical m d.name.text (Collection.header d fn r) sig actual ∧
        Shows output (display m (published env m d.name.text (Collection.header d fn r))) := by
  obtain ⟨r,ret,_,m,mem,package,name,initial,act,h⟩ := decl
  refine ⟨r,ret,m,mem,package,name,initial,act,h,?_⟩
  rw [←package] at ok
  rw [←name] at pick_
  exact h.query pub pick_ ok

end ViveProofs.Inference.Package.Implementation.Transfer
