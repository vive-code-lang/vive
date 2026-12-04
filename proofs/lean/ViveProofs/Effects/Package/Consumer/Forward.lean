-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Consumer.Documents
import ViveProofs.Effects.Package.Types.Verified

/-! The selected contract in a consumer is the terminal producer
    contract after all nested forwarding bindings. Both packages
    use that same expected signature for implementation checking. -/
namespace ViveProofs.Effects.Package.Consumer
open Vive.Surface Vive.Surface.Package
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M]

def Delivered (trace : Manifest.Trace M) (docs : List Lean.Json) (i : Inputs) (t : Preparation.Stages)
    (out : Lean.Json) (j : Inputs) (u : Preparation.Stages) (m : Interface) (n : String) (f : Member) (recv : Interface) :=
  ∃ entry sig physical, Types.OriginOf trace docs i t m n f sig ∧ Types.Compared i.scope t m n f sig ∧
    Imported i t.checked.env out m n f j.scope recv entry sig physical ∧ Types.Compared j.scope u recv n entry sig

theorem Transferred.delivered {trace : Manifest.Trace M} (h : Transferred i t out j u m n f recv)
    (src : Types.Verified trace docs i t m n f) : Delivered trace docs i t out j u m n f recv := by
  obtain ⟨sig,origin,actual,source,worker,checked⟩ := src
  obtain ⟨entry,expected,physical,header,installed,dst⟩ := h
  cases Option.some.inj (source.symm.trans installed)
  exact ⟨entry,sig,physical,origin,⟨actual,source,worker,checked⟩,header,dst⟩

theorem package_forward (source : Manifest.runtime.Returns (inputFiles dir pkg ordinary specs docs choices overlay) i)
    (produce : prepare i provider retain deps = .ok out) (names : Types.FromSources docs)
    (target : Manifest.runtime.Returns (inputFiles dir' pkg' ordinary' specs' docs' choices' overlay') j)
    (consume : prepare j provider' retain' deps' = .ok out') :
    ∃ trace t u, Manifest.Captured Manifest.runtime pkg ordinary specs docs trace i ∧
      Preparation.Run i provider retain deps t out ∧ Preparation.Run j provider' retain' deps' u out' ∧
      ∀ m ∈ i.modules, Reads ⟨pkg,specs,docs⟩ ⟨pkg',specs',docs'⟩ out.logical m.origin →
        ∃ recv doc, Connected i j out.logical m recv doc ∧ ∀ (n : String) f, m.members[n]? = some f → f.public →
          Delivered trace docs i t out.logical j u m n f recv := by
  obtain ⟨trace,_,cap⟩ := Manifest.input_files source
  obtain ⟨t,u,run,run',linked⟩ := package_transfer source produce target consume
  refine ⟨trace,t,u,cap,run,run',?_⟩
  intro m mem read
  obtain ⟨recv,doc,con,get⟩ := linked m mem read
  exact ⟨recv,doc,con,fun n f hit pub => (get n f hit pub).delivered (Types.verified cap run names mem hit)⟩

end ViveProofs.Effects.Package.Consumer
