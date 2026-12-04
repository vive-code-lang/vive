-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Inline
import ViveProofs.CoreSyntax.StorageOp.Data.Meaning

/-! All payload and host member names originate in declarations.
    Variadic transfer operands correspond to assigned slots. -/
namespace ViveProofs.CoreSyntax.StorageOp.Data

private theorem place (names : Names s) (h : SystemOp.Place s n i) : Place n := names _ _ h

private theorem transfer (names : Names s) (h : Transfer rs s mode n ws op) : Place n ∧ ∀ w ∈ ws, Place w := by
  obtain ⟨_,_,base,⟨_,_,assigned,_⟩,_⟩ := h
  exact ⟨place names base,assigned.lexical names⟩

private theorem variant (names : Names s) (env : NominalNames rs) (h : Variant rs s mode n arm ws op) :
    Place n ∧ Header.Name arm ∧ ∀ w ∈ ws, Place w := by
  obtain ⟨_,_,_,_,_,base,⟨_,_,r,_,hit,_,tag,_⟩,assigned,_⟩ := h
  exact ⟨place names base,label (env.cases r hit.member) tag,assigned.lexical names⟩

private theorem host (names : Names s) (env : NominalNames rs)
    (h : Args.one Vive.Core.Operation.host (HostField rs s dst src path) op) :
    Operands "field" [dst,src,path] := by
  obtain ⟨_,member,_⟩ := h
  obtain ⟨out,base,field⟩ := member.lexical names env
  exact ⟨out,base,field,rfl⟩

theorem lexical (names : Names s) (env : NominalNames rs) : Meaning rs s ws op → Form ws := by
  form_cases Meaning via Meaning.match_1 on ws as h
  all_goals first | exact transfer names h | exact variant names env h | exact host names env h | skip
  all_goals simp only [Args.one,Args.two,Args.three,Duplicate,Drop,SystemOp.Meaning] at h
  all_goals repeat' rcases h with ⟨_,h⟩
  all_goals repeat' apply And.intro
  all_goals try rfl
  all_goals solve_by_elim [place names,names.typed,names.word]

end ViveProofs.CoreSyntax.StorageOp.Data
