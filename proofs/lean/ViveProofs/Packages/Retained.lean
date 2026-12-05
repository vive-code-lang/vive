-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Retained.Symbols
import ViveProofs.Packages.Retained.Names

/-! VC-012/013. A package ABI records the provider's retained
    positions, including local reference inputs and the greatest
    word and descriptor permissions through forwarding calls. -/
namespace ViveProofs.Packages.Retained
open Vive.Core Vive.Compiler.Package
open Inputs (Distinct)

theorem described (h : Publication.Describes p g deps hidden source q without uses m) (names : Distinct g) :
    i ∈ m.abi.retained ↔ Inputs.Retained g m.signature.name i := by
  have same : m.signature.name = source.name := by
    rw [h.signature,Publication.mark]; split <;> rfl
  rw [h.abi.retained,same,Inputs.retained_iff names]

theorem refreshes (ok : refresh image deps = .ok result) :
    ∃ p g, Publication.Refreshed image result deps p g ∧ Distinct g ∧
      ∀ m ∈ result.members, ∀ i, i ∈ m.abi.retained ↔ Inputs.Retained g m.signature.name i := by
  obtain ⟨p,g,h⟩ := Publication.refreshed ok
  have names := publication (linked h.linked) h.selected
  refine ⟨p,g,h,names,?_⟩
  intro m hit i
  obtain ⟨_,_,_,_,abi⟩ := h.inputs m hit
  exact described abi names

def BoundaryABI (l : Placement) (out : LinkPlan) :=
  ∀ n b, (n,b) ∈ out.facts → suppliedLeaf l.workers.graph.records l.workers.byName[n]!.decl = none →
    ∃ abi, b.body = Body.pack (opaqueBody l.workers.byName[n]! abi) ∧
      ∀ i, i ∈ abi.retained ↔ Inputs.Retained l.workers.graph n i

theorem emits (h : Plans.Certificate p es trust opts obj pub mode sel out l ws hs)
    (d : Distinct l.workers.graph) : BoundaryABI l out := by
  intro n b mem own
  obtain ⟨_,_,derive⟩ := h.layout.facts
  obtain ⟨abi,proof_,pack⟩ := (derive n).defined own
  exact ⟨abi,(h.fact.mp mem).2 ▸ pack,fun i => proof_.retained.symm ▸ Inputs.retained_iff d⟩

/-- The native symbol table identifies each selected declaration, so
    published boundary masks are exact even when selection introduces
    instance workers and generated key helpers. -/
def Complete (req : LinkRequest) (units : List Vive.Compiler.Package.Unit) (out : LinkPlan) :=
  ∃ p l, link units = .ok p ∧ Receipts.before req units = .ok l ∧ Distinct l.workers.graph ∧ BoundaryABI l out

open ViveProofs.Typing.Producer.Templates (Library)

/-- A successful package link publishes exactly the retained source
    positions of each concrete worker in its materialized graph. -/
private theorem masks {req : LinkRequest} (ran : req.compile units = .ok out)
    (keys : out.specialized = false ∨ Library) : Complete req units out := by
  obtain ⟨p,read,more⟩ := Result.bind_ok ran
  obtain ⟨l,ready,plan⟩ := Result.bind_ok more
  obtain ⟨_,_,info⟩ := Products.linked plan
  have layout := Layout.derived ready
  obtain ⟨_,_,b⟩ := layout.sources
  have d : Distinct l.workers.graph := by
    rcases keys with plain|lib
    · exact worker_names b (by simpa [info.specialized] using plain)
    · exact b.distinct lib
  exact ⟨p,l,read,by rw [Receipts.before,read]; exact ready,d,emits ⟨layout,info⟩ d⟩

theorem compiled {req : LinkRequest} (ran : req.compile units = .ok out) (plain : out.specialized = false) :
    Complete req units out := masks ran (.inl plain)

theorem archived (library : Library) {req : LinkRequest} (ran : req.compile units = .ok out) :
    Complete req units out := masks ran (.inr library)

end ViveProofs.Packages.Retained
