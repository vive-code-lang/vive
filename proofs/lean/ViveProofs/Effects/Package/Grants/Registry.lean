-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Entry
import ViveProofs.Effects.Package.Grants.Index
import ViveProofs.Inference.Package.Implementation.Table

/-! Public grants apply to the actual callable registry, including
    names implemented by an external provider. At a key with a
    checked body, the compiler reports its transitive requirement.
    A key outside the checked bodies retains its original contract. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M} {n : String}

theorem without_bodies (run : Preparation.Run i provider retain deps t out) (empty : t.sources.sources = #[]) :
    t.checked.env.signatures = t.imported.env.signatures := by
  have h := run.checked
  rw [empty] at h
  obtain ⟨_,pass,eq⟩ := Preparation.empty_iff.mp h
  obtain ⟨ls,form⟩ := Environment.imported pass
  rw [eq,form]

theorem alternatives (run : Preparation.Run i provider retain deps t out) (name : String) :
    t.checked.env.signatures[name]? = t.imported.env.signatures[name]? ∨
      ∃ p, t.checked.pipeline = some p ∧ ∃ row ∈ p.checked.functions, row.decl.name.text = name := by
  by_cases empty : t.sources.sources = #[]
  · exact .inl (by rw [without_bodies run empty])
  obtain ⟨_,p,active,pipe,env⟩ := run.active empty
  by_cases here : ∃ row ∈ p.checked.functions, row.decl.name.text = name
  · exact .inr ⟨p,pipe,here⟩
  left
  rw [env,pipeline_external active.pipeline (fun row mem eq => here ⟨row,mem,eq⟩)]

theorem permission (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out)
    (known : Known i.scope owner) (slot : owner.members[n]? = some f) (pub : f.public)
    (sig : t.checked.env.signatures[key owner n]? = some physical) :
    "spawn" ∈ physical.effects ↔ Permits f.effects := by
  rcases alternatives run (key owner n) with retained|⟨p,pipe,row,mem,name⟩
  · rw [retained] at sig
    have input := (Headers.captured_iff cap run.imported known slot).mp sig
    rw [input.effects]
    simp [Permits]
  obtain ⟨_,active,env⟩ := run.pipeline pipe
  rw [env] at sig
  exact (active.admits.signature_required sig).trans (accurate cap run pipe owner known n f slot pub row mem name).2

def Registry (scope : Scope) (env : TypeEnv) := ∀ m, Known scope m → ∀ (n : String) hdr, m.members[n]? = some hdr → hdr.public →
  ∃ sig, env.signatures[key m n]? = some sig ∧ ("spawn" ∈ sig.effects ↔ Permits hdr.effects)

theorem registry (cap : Manifest.Captured o pkg ordinary specs docs trace i) (run : Preparation.Run i provider retain deps t out) :
    Registry i.scope t.checked.env := by
  intro m known n hdr slot pub
  obtain ⟨_,sig,_,found,_⟩ := Inference.Package.Implementation.prepared_table cap run m known n hdr slot
  exact ⟨sig,found,permission cap run known slot pub found⟩

theorem input_registry (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider retain deps = .ok out) : ∃ t, Preparation.Run i provider retain deps t out ∧ Registry i.scope t.checked.env := by
  obtain ⟨_,_,cap⟩ := Manifest.input_files read
  obtain ⟨t,run⟩ := Preparation.stages ok
  exact ⟨t,run,registry cap run⟩

theorem index_registry (read : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (ok : prepare i provider true deps = .ok out) : ∃ idx, out.index? = some idx ∧ Registry i.scope idx.types := by
  obtain ⟨t,run,reg⟩ := input_registry read ok
  have built := run.materialize
  rw [run.index]
  cases hit : t.checked.pipeline <;> rw [hit] at built
  · simp [materialize,pure,Except.pure] at built
    rw [←built]
    exact ⟨_,rfl,reg⟩
  obtain ⟨idx,have_,_,env,_⟩ := Inference.Package.Workers.retained built
  exact ⟨idx,have_,env.symm ▸ reg⟩

end ViveProofs.Effects.Package.Grants
