-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Manifest.Origin
import ViveProofs.Effects.Package.Types.Path
import ViveProofs.Effects.Package.Types.Snapshot
import ViveProofs.Inference.Package.Implementation.Table

/-! A public alias inherits the terminal contract minus precisely its
    bound inputs. The compiler installs that declaration, then checks
    the provider's actual positional types, modes, result and loans. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open Inference.Package.Implementation (Agreement loans prepared_table)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

def Compared (scope : Scope) (t : Preparation.Stages) (m : Interface) (n : String) (f : Member) (expected : FunctionType) :=
  ∃ actual, t.imported.env.signatures[key m n]? = some expected ∧ t.checked.env.signatures[key m n]? = some actual ∧
    Agreement scope m f expected actual (loans t.checked.env (key m n))

theorem registered (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t out) (owner_ : Known i.scope m) (claim : m.members[n]? = some f)
    (meta : Unchanged source m) (contract_ : resolvedSignature trace.scope source f = .ok expected) :
    Compared i.scope t m n f expected := by
  have snap := snapshot cap.batch cap.source_scope.1 cap.source_scope.2
  have req := snap.signature meta contract_
  obtain ⟨old,actual,hdr,got,match_⟩ := prepared_table cap run m owner_ n f claim
  have first := Headers.resolved_iff.mpr match_.header
  cases Except.ok.inj (req.symm.trans first)
  exact ⟨actual,hdr,got,match_⟩

def Derived (trace : Manifest.Trace M) (docs : List Lean.Json) (i : Inputs) (t : Preparation.Stages)
    (m : Interface) (n : String) (fn : Member) :=
  ∃ b ∈ trace.bundles, Closed trace.scope b.catalog m ∧ ∃ o k original skip,
    Inherits trace.scope b.catalog n fn o k original skip ∧
    (fn.public → Manifest.Origin docs trace.bundles o original) ∧
    ∀ xs ret, Contract trace.scope o original xs ret → Compared i.scope t m n fn (physical (remaining skip xs) ret original)

theorem derived (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (local_ : m ∈ i.modules) (member : m.members[n]? = some f) : Derived trace docs i t m n f := by
  obtain ⟨b,mem,changed⟩ := cap.public_source local_
  have known := cap.source_scope.2 b.catalog (cap.incoming mem)
  have source := (changed.member _ _).mp member
  obtain ⟨o,key_,original,skip,path⟩ := contract cap.source_scope.1 known source
  refine ⟨b,mem,changed,o,key_,original,skip,path,?_,?_⟩
  · exact fun pub => cap.origin path.known path.lookup (path.public pub)
  exact fun _ _ type_ => registered cap run (cap.exported.2.1.loaded _ local_) member changed.header
    (path.normalized cap.source_scope.1 type_)

theorem input_signatures (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (ok : prepare inputs provider retain deps = .ok out) :
    ∃ trace t, Manifest.Captured Manifest.runtime pkg ordinary specs docs trace inputs ∧
      Preparation.Run inputs provider retain deps t out ∧ ∀ m ∈ inputs.modules, ∀ (n : String) f,
        m.members[n]? = some f → Derived trace docs inputs t m n f := by
  obtain ⟨trace,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨trace,t,cap,run,fun _ mem _ _ hit => derived cap run mem hit⟩

end ViveProofs.Effects.Package.Types
