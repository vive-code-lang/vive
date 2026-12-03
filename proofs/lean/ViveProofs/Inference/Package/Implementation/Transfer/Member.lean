-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Header
import ViveProofs.Effects.Package.Emission.Rows

/-! Successful package preparation associates each public
    source member with its checked contract and published JSON
    entry. Reloading that entry preserves its parameter and
    result syntax, including the selected parent annotations. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open ViveProofs.Effects.Package
open ViveProofs.Json (field?)
open Transport (exported)

def published (env : TypeEnv) (m : Interface) (n : String) (f : Member) :=
  Publication.loanOrigins f (loans env (key m n))

structure Offered (s : Scope) (env : TypeEnv) (doc : Lean.Json) (m : Interface) (n : String)
    (f : Member) (logical physical : FunctionType) : Prop where
  registered : env.signatures[key m n]? = some physical
  checked : Agreement s m f logical physical (loans env (key m n))
  field : field? doc m.origin = some (Emission.view s env m).api
  visible : published env m n f ∈ exported (Emission.view s env m)

theorem Offered.distinct (h : Offered s env doc m n f logical physical) :
    Transfer.distinct (published env m n f).params := by
  rw [Transfer.distinct,published,loan_labels]
  exact h.checked.matched.positions.1

variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

theorem offered (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t out)
    (mem : m ∈ i.modules) (defined : m.members[n]? = some f) (pub : f.public) :
    ∃ logical physical, Offered i.scope t.checked.env out.logical m n f logical physical := by
  have known_ := cap.exported.2.1.loaded
  let env := t.checked.env
  have order := (Effects.Package.Headers.acquired cap (known_ _ mem) n).mpr (by
    simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,defined])
  obtain ⟨logical,physical,_,registered,info⟩ := prepared_table cap run m (known_ _ mem) n f defined
  have visible : (Emission.view i.scope env m).members[n]? = some (published env m n f) := by
    rw [Emission.lookup,if_pos order,defined]
    change some (Emission.advertised env m n f) = _
    rw [advertised f pub]
    rfl
  refine ⟨logical,physical,registered,info,?_,Transport.exported_iff.mpr ⟨n,order,visible,pub⟩⟩
  rw [run.logical]
  exact Emission.sent mem (Emission.owned known_ mem)

def PublicContracts (i : Inputs) (env : TypeEnv) (doc : Lean.Json) :=
  ∀ m ∈ i.modules, ∀ (n : String) f, m.members[n]? = some f → f.public → ∃ a b, Offered i.scope env doc m n f a b

theorem input_public (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) inputs)
    (ok : prepare inputs provider retain deps = .ok out) :
    ∃ t, Preparation.Run inputs provider retain deps t out ∧ PublicContracts inputs t.checked.env out.logical := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨t,run,fun _ mem _ _ found pub => offered cap run mem found pub⟩

theorem roundtrip {m : Interface} (read : Interface.fromApi m.api = .ok out)
    (mem : f ∈ exported m) (unique : distinct f.params) : ∃ g, Transport.Stored out g ∧ Copied f g := by
  have imported := Transport.loaded_rows read (Transport.array m)
  have listed : Transport.tagged m f ∈ Transport.rows m := Array.mem_map.mpr ⟨f,mem,rfl⟩
  obtain ⟨g,decode⟩ := imported.parses _ listed
  exact ⟨g,(imported.members _).mpr ⟨_,listed,decode⟩,tagged_transfer unique decode⟩

structure Received (s : Scope) (m : Interface) (original : Member) (logical : FunctionType)
    (owner : Interface) (entry : Member) : Prop where
  module_ : owner.name = m.name
  package : owner.package = m.package
  stored : Transport.Stored owner entry
  copied : Copied original entry
  resolved : resolvedSignature s m entry = .ok logical

theorem Offered.reloaded (h : Offered s env logical m n f expected worker)
    (read : field? logical m.origin = some j) (ok : Interface.fromApi j = .ok owner) :
    ∃ entry, Received s m (published env m n f) expected owner entry := by
  cases Option.some.inj (h.field.symm.trans read)
  obtain ⟨mod,pkg⟩ := Transport.imported_address ok
  obtain ⟨g,stored,copy_⟩ := roundtrip ok h.visible h.distinct
  exact ⟨g,mod,pkg,stored,copy_,copy_.resolves h.checked.header⟩

end ViveProofs.Inference.Package.Implementation.Transfer
