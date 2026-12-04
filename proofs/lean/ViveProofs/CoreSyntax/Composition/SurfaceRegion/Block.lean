-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Syntax
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Compiler
import ViveProofs.CoreSyntax.Ebnf.StorageProc.Reference

/-! An embedded procedure has a complete C0 derivation whose
    payload terminal holds the Surface derivation. The located
    interval exposes the actual reader's capture and cursor. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Grammar (Rules Closed Derives)
open Ebnf (Reference Aligned)
open Ebnf.StorageProc (Link shapes Head printed)

def Paired (sg cg : Rules) (path : String) (hd : List String) (x : Region) :=
  ∃ terms, Aligned (printed hd) terms ∧
    Joined sg path x.first.number cg (.ref "storage-proc") (terms ++ tape x ++ [["end"],["\n"]])

theorem Valid.procedure (r : Link cg) (closed : Closed sg) (start : Head hd) (ok : Valid sg path x) :
    Paired sg cg path hd x := by
  obtain ⟨_,_,begin_⟩ := start
  obtain ⟨terms,same,h⟩ := r.head begin_
  have body_ : Joined sg path x.first.number cg (.ref "storage-body") (tape x) :=
    .ref (r.forms _ Ebnf.StorageProc.body (by simp [shapes])) (.right (ok.embedded r closed))
  have tail_ := Derives.seq body_ (Derives.seq (mark "end") newline)
  refine ⟨terms,same,.ref (r.forms _ Ebnf.StorageProc.block (by simp [shapes])) ?_⟩
  rw [List.append_assoc]
  exact .seq (retained h) tail_

def Block (sg : Rules) (path hd : String) (rs : List String) :=
  Head (words false hd) ∧ Complete sg path rs

def block (c : Closed sg) (path hd rs) : Decidable (Block sg path hd rs) :=
  letI := complete c path rs
  inferInstanceAs (Decidable (_ ∧ _))

theorem Block.original (r : Reference md) (c : Closed sg) (h : Block sg path hd rs) :
    ∃ x, Located (printRows rs) x ∧ x.last.number = rs.length ∧ Valid sg path x ∧
      Paired sg r.rules path (words false hd) x := by
  obtain ⟨head,x,origin,last,member⟩ := h
  exact ⟨x,origin,last,member,member.procedure r.procedureRules c head⟩

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
