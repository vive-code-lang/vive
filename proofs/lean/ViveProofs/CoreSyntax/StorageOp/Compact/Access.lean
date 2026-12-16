-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Compact.Meaning
import Vive.Core.Check.Resolve.Storage

/-! Length and last-item queries can borrow the cursor.
    The cursor must be owned to close or advance it. -/
namespace ViveProofs.CoreSyntax.StorageOp.Compact
open Vive.Core
open Check (compactElem resolveCompactOp)
open Header (bind_iff)
open SystemOp (typed_iff)

theorem elem_iff : compactElem s i = .ok t ↔ (s.slot i).ty = .compact t := by
  unfold compactElem; split <;> simp_all [pure,Except.pure,throw]

theorem length_iff : resolveCompactOp rs s ["compact.len",dst,src] = .ok op ↔
    Meaning s ["compact.len",dst,src] op := by
  constructor
  · intro ok
    obtain ⟨c,read,more⟩ := bind_iff.mp ok
    split at more <;> try contradiction
    all_goals obtain ⟨i,target,eq⟩ := bind_iff.mp more
    all_goals refine ⟨c,i,?_,typed_iff.mp target,Except.ok.inj eq⟩
    · rename_i e; exact ⟨_,.inl ⟨read,e⟩⟩
    · rename_i e; exact ⟨_,.inr ⟨read,e⟩⟩
  · rintro ⟨c,i,⟨elem,base|base⟩,dst,rfl⟩
    all_goals refine bind_iff.mpr ⟨c,base.1,?_⟩
    all_goals rw [base.2]; exact bind_iff.mpr ⟨i,typed_iff.mpr dst,rfl⟩

theorem last_iff : resolveCompactOp rs s ["compact.last",dst,src] = .ok op ↔
    Meaning s ["compact.last",dst,src] op := by
  constructor
  · intro ok
    obtain ⟨c,read,more⟩ := bind_iff.mp ok
    split at more <;> try contradiction
    all_goals obtain ⟨i,target,eq⟩ := bind_iff.mp more
    all_goals refine ⟨c,_,?_,i,ref_iff.mp target,Except.ok.inj eq⟩
    · rename_i e; exact .inl ⟨read,e⟩
    · rename_i e; exact .inr ⟨read,e⟩
  · rintro ⟨c,elem,base|base,i,dst,rfl⟩
    all_goals refine bind_iff.mpr ⟨c,base.1,?_⟩
    all_goals rw [base.2]; exact bind_iff.mpr ⟨i,ref_iff.mpr dst,rfl⟩

end ViveProofs.CoreSyntax.StorageOp.Compact
