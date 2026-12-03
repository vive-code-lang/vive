-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Declarations.Layers
import ViveProofs.Packages.Acceptance.Typed

/-! VC-012/017. The first publishing image supplies each declaration.
    For a layered set of producer images, the nominal growth bound
    survives coalescing, specialization and archive symbol assignment. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core Vive.Compiler.Package
open Records (Valid)
variable {req : LinkRequest}

theorem placed (owned : Owned us) (order : Layered us) (ran : Receipts.before req us = .ok l) :
    ∃ p, link us = .ok p ∧ Files us p.records ∧ Valid p.records ∧ Valid l.workers.graph.records := by
  obtain ⟨p,read,placement⟩ := Result.bind_ok ran
  have source_ := typed read owned order
  obtain ⟨_,_,base⟩ := (Layout.derived placement).sources
  refine ⟨p,read,linked read,source_,?_⟩
  rw [base.renamed]
  have checked := Records.selected source_ base.selected
  exact checked

def Accepted (req : LinkRequest) (us : Images) :=
  Preparation.Accepted req us ∧
    ∀ l, Receipts.before req us = .ok l → Acceptance.Typed.Ready l req.exports (req.options us)

theorem criterion (lib : Preparation.Law) (owned : Owned us) (order : Layered us) :
    (∃ out, req.compile us = .ok out) ↔ Accepted req us := by
  have done (l) (ok : Receipts.before req us = .ok l) := placed owned order ok
  constructor
  · intro made
    refine ⟨((Acceptance.criterion lib req us).mp made).1,fun l ran => ?_⟩
    obtain ⟨_,read,_,valid,_⟩ := done l ran
    exact (Acceptance.Typed.compile read ran (.inl valid.growth)).mp made
  · rintro ⟨before,valid⟩
    obtain ⟨l,ran⟩ := (lib req us).mpr before
    obtain ⟨_,read,_,decl,_⟩ := done l ran
    exact (Acceptance.Typed.compile read ran (.inl decl.growth)).mpr (valid l ran)

end ViveProofs.Packages.Declarations
