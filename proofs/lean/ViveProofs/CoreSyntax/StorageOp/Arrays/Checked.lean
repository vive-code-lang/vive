-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Arrays.Meaning
import ViveProofs.CoreSyntax.StorageOp.Arrays.Open
import ViveProofs.CoreSyntax.StorageOp.Arrays.Project
import ViveProofs.CoreSyntax.StorageOp.Arrays.ViewAccess
import ViveProofs.CoreSyntax.StorageOp.Arrays.Fixed
import ViveProofs.CoreSyntax.StorageOp.Arrays.Lengths
import ViveProofs.CoreSyntax.StorageOp.Arrays.Slices

/-! Resolve an array, typed view or slice with all indices,
    object descriptions and transfer conditions intact. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (resolveOp)
open Header (bind_iff)
open SystemOp (typed_iff word_iff)

private theorem prefixCell_iff : Check.prefixCell s a = .ok (i,n,t) ↔ SystemOp.Typed s a (.arrayPrefix n t) i := by
  constructor
  · intro h
    obtain ⟨j,found,more⟩ := bind_iff.mp h
    split at more <;> try contradiction
    cases Except.ok.inj more
    exact ⟨found,by assumption⟩
  · rintro ⟨ix,ty⟩
    refine bind_iff.mpr ⟨i,ix,?_⟩
    rw [ty]
    rfl

theorem checked_iff (h : Active arrayOps key) :
    resolveOp p s (key::args) = .ok op ↔ Meaning p.records s (key::args) op := by
  inline_cases Meaning via Meaning.match_1 with h on key
  all_goals try simp only [←open_iff,←project_iff (p := p),←length_iff (p := p),
    ←read_iff (p := p),←write_iff (p := p),←fill_iff (p := p),←get_iff (p := p),←exchange_iff (p := p),
    ←array_length_iff (p := p),←slice_open_iff (p := p),←slice_length_iff (p := p),←slice_get_iff (p := p),
    ←slice_equal_iff (p := p)]
  all_goals try rfl
  all_goals simp only [Prefix,Args.one,Args.two,Prod.exists,prefixCell_iff,word_iff,
    Find,Args.three,Table,bind_iff,typed_iff,pure_bind,refused_bind,forbid,Types.each_iff,
    Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_lt,pure,Except.pure,Except.ok.injEq,exists_and_left,and_assoc,true_and,exists_const]
  all_goals rfl

theorem tagged (h : Meaning rs s ws op) : Tagged arrayOps ws := by
  prove_tagged Meaning via Meaning.match_1 with h on ws

end ViveProofs.CoreSyntax.StorageOp.Arrays
