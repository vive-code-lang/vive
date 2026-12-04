-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.WordOp.Primitive
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Direct word shifts, leading and trailing zero counts,
    and paired division results at the production resolver. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core
open Check (resolveOp resolveOrdinaryOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

theorem primitive_iff (h : Active wordOps k) :
    resolveOp p s (k::args) = .ok op ↔ Primitive s (k::args) op := by
  inline_cases Primitive via Primitive.match_1 with h on k
  all_goals try simp only [pure_bind,refused_bind,forbid,beq_iff_eq]
  all_goals simp only [bind_iff,typed_iff,word_iff,width_iff,Args.two,Args.three,Args.four,pure,Except.pure,
    Except.ok.injEq,exists_and_left,exists_and_right,throw]

theorem primitive_tagged (h : Primitive s ws op) : Tagged wordOps ws := by
  prove_tagged Primitive via Primitive.match_1 with h on ws

theorem primitive_form_on (names : NamesOn s ws) : Primitive s ws op → Form ws := by
  form_cases Primitive via Primitive.match_1 on ws as h
  all_goals simp only [Args.two,Args.three,Args.four] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals expose_names names
  all_goals solve_by_elim [Named.typed,Named.word,Width.valid]

theorem primitive_form (names : Names s) : Primitive s ws op → Form ws :=
  primitive_form_on (names.on _)

end ViveProofs.CoreSyntax.StorageOp.WordOp
