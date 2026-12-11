-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve.Keys
import ViveProofs.CoreSyntax.StorageOp.Key.Meaning
import ViveProofs.CoreSyntax.StorageOp.Cases

/-! Structural operations select an indexed pair with matching
    types. Comparing words produces the scalar order instruction. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key
open Vive.Core
open Check (resolveKeyOp)
open Header (bind_iff)
open SystemOp (typed_iff)

private theorem order_iff : resolveKeyOp p s ["value.cmp",dst,a,b] = .ok op ↔
    Ordered p.records s dst a b op := by
  constructor
  · intro ok
    obtain ⟨i,left,more⟩ := bind_iff.mp ok
    obtain ⟨_,key,more⟩ := bind_iff.mp more
    obtain ⟨j,right,more⟩ := bind_iff.mp more
    refine ⟨i,⟨left,admits_iff.mp key⟩,j,?_⟩
    by_cases eq : (s.slot i).ty = .word <;>
      simp only [beq_iff_eq,eq,↓reduceIte,pure_bind] at more
    all_goals obtain ⟨k,out,emit⟩ := bind_iff.mp more
    all_goals refine ⟨k,typed_iff.mp right,typed_iff.mp out,?_⟩
    all_goals simp only [compare,eq,↓reduceIte]; exact Except.ok.inj emit
  · rintro ⟨i,⟨left,key⟩,j,k,right,out,rfl⟩
    refine bind_iff.mpr ⟨i,left,bind_iff.mpr ⟨(),admits_iff.mpr key,bind_iff.mpr ⟨j,typed_iff.mpr right,?_⟩⟩⟩
    by_cases eq : (s.slot i).ty = .word <;>
      simp [compare,eq,typed_iff.mpr out,bind,Except.bind,pure,Except.pure]

theorem resolve_iff : resolveKeyOp p s ws = .ok op ↔ Meaning p.records s ws op := by
  rcases ws with _ | ⟨key,args⟩
  · exact iff_false_intro (by intro h; cases h)
  delta resolveKeyOp Meaning
  delta resolveKeyOp.match_1 Meaning.match_1
  dsimp only
  repeat' (apply Cases.tag <;> intro c <;> try subst key)
  all_goals repeat' (apply Cases.args <;> try (intro hd rest))
  all_goals first | exact iff_false_intro (by intro h; cases h) | (rw [←order_iff (p := p)]; rfl) | skip
  all_goals try simp only [show ("ref.cmp" == "ref.eq") = false by decide,show ("ref.eq" == "ref.cmp") = false by decide,
    beq_self_eq_true,Bool.false_eq_true,↓reduceIte]
  all_goals simp only [Related,Borrowed,Value,Args.one,Args.two,bind_iff,typed_iff,referent_iff,
    pure,Except.pure,Except.ok.injEq,exists_and_left,exists_and_right,requires_iff]
  all_goals simp only [SystemOp.Typed,SystemOp.Place,and_assoc,exists_and_left,requires_iff,↓reduceIte,Bool.false_eq_true]
  all_goals try simp only [←exists_and_right,and_assoc]

end ViveProofs.CoreSyntax.StorageOp.Key
