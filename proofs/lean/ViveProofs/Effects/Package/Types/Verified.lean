-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Normalized
import ViveProofs.Effects.Package.Types.Prepared

/-! With source-issued dependency type names, successful package
    compilation derives both installed contracts along each
    forwarding path. The surviving positions are selected by the
    accumulated bound labels. The result and authority coincide. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def OriginOf (trace : Manifest.Trace M) (docs : List Lean.Json) (i : Inputs) (t : Preparation.Stages)
    (m : Interface) (n : String) (fn : Member) (expected : FunctionType) :=
  ∃ b ∈ trace.bundles, Closed trace.scope b.catalog m ∧ ∃ src owner k original names xs ret,
    Normalized trace.scope b.catalog n fn src k original names xs ret ∧
    (fn.public → Manifest.Origin docs trace.bundles src original) ∧
    Known i.scope owner ∧ Unchanged src owner ∧ owner.members[k]? = some original ∧
    Compared i.scope t owner k original (physical xs ret original) ∧
    expected = physical (remaining names xs) ret original

def Verified (trace : Manifest.Trace M) (docs : List Lean.Json) (i : Inputs) (t : Preparation.Stages)
    (m : Interface) (n : String) (fn : Member) :=
  ∃ sig, OriginOf trace docs i t m n fn sig ∧ Compared i.scope t m n fn sig

theorem verified (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (extern : FromSources docs) (local_ : m ∈ i.modules) (member : m.members[n]? = some f) : Verified trace docs i t m n f := by
  obtain ⟨b,mem,closed⟩ := cap.public_source local_
  have known := cap.source_scope.2 b.catalog (cap.incoming mem)
  obtain ⟨o,k,src,names,xs,ret,h⟩ := normalize (tables cap extern) cap.source_scope.1 known (installed cap run.imported)
    ((closed.member n f).mp member)
  have hr := h.route
  obtain ⟨next,found,meta,slot⟩ := achieved cap hr.known (.member hr.lookup)
  exact ⟨_,⟨b,mem,closed,o,next,k,src,names,xs,ret,h,fun pub => cap.origin hr.known hr.lookup (hr.public pub),found,meta,slot,
    registered cap run found slot meta h.terminal.actual,rfl⟩,
    registered cap run (cap.exported.2.1.loaded _ local_) member closed.header h.final⟩

theorem input_normalized (acquire : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider retain deps = .ok out) (names : FromSources docs) :
    ∃ trace t, Manifest.Captured Manifest.runtime pkg ordinary specs docs trace i ∧ Preparation.Run i provider retain deps t out ∧
      ∀ m ∈ i.modules, ∀ (n : String) f, m.members[n]? = some f → Verified trace docs i t m n f := by
  obtain ⟨trace,_,cap⟩ := Manifest.input_files acquire
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨trace,t,cap,run,fun _ local_ _ _ hit => verified cap run names local_ hit⟩

end ViveProofs.Effects.Package.Types
