-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Match
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Children.Typed

/-! Dispatch the original physical variant statements. A value
    match emits its branches immediately. A match call retains
    its typed target and original arguments for later resolution.
    A variant return injects the payload before the success exit. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant
open Grammar (Rules Rule)
open Grammar.Rule (ref literal token)
open Vive.Frontend.Body (appendStatement resolveCall)
open Vive.Core.Syntax.Variants (matchSlot)

def matching := Rule.seq (literal "match") (.seq (token "CORE-NAME") (ref "storage-branches"))

def Linked (g : Rules) := Schema g ∧ g.lookup "storage-match" = some matching

instance : Decidable (Linked g) := by unfold Linked; infer_instance

theorem syntax_iff (link : Linked g) :
    Accepts g (ref "storage-match") ("match"::value::ws) ↔ Grammar.Lexical.PhysicalName value ∧ ∃ as_, Arms ws as_ ∧ Declared as_ := by
  rw [reference link.2,matching,keyword]
  simp only [coreName_first,arms_iff link.1,List.cons.injEq,true_and,exists_eq_left']
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,valid,h⟩; exact ⟨valid,h⟩
  · rintro ⟨valid,h⟩; exact ⟨_,_,⟨rfl,rfl⟩,valid,h⟩

theorem direct (src : (ln : Line).words = "match"::value::ws) (plain : value ≠ "call") :
    appendStatement resolve records p ln = .ok q ↔ Produced records p ln (matchSlot value) ws q := by
  simp [appendStatement,src,plain,match_iff]

theorem dispatch (link : Linked g) (src : (ln : Line).words = "match"::value::ws) (plain : value ≠ "call") :
    (Accepts g (ref "storage-match") ln.words ∧ appendStatement resolve records p ln = .ok q) ↔
      Grammar.Lexical.PhysicalName value ∧ ∃ r arms, VariantOf records p (matchSlot value) r ∧ Arms ws arms ∧
        Declared arms ∧ Coverage r arms ∧ q = compile p ln (matchSlot value) arms := by
  rw [direct src plain,src,syntax_iff link]
  constructor
  · rintro ⟨⟨v,a,read_,named⟩,r,arms,h,other,cover_,result⟩
    cases Except.ok.inj ((read_iff.mpr read_).symm.trans (read_iff.mpr other))
    exact ⟨v,r,a,h,read_,named,cover_,result⟩
  · rintro ⟨v,r,arms,h,read_,named,cover_,result⟩
    exact ⟨⟨v,arms,read_,named⟩,r,arms,h,read_,cover_,result⟩

theorem call_iff (src : (ln : Line).words = "match"::"call"::target::rest) :
    appendStatement resolve records p ln = .ok out ↔ ∃ tys, Children.Typed resolve p.params target tys ∧
      out = {p with body:=p.body.push {ln with content:="match call"::target::rest,resolvedCall:=some tys}} := by
  simp only [appendStatement,src,Header.bind_iff,Children.resolve_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨_,⟨tys,h,rfl⟩,rfl⟩; exact ⟨tys,h,rfl⟩
  · rintro ⟨tys,h,rfl⟩; exact ⟨_,⟨tys,h,rfl⟩,rfl⟩

theorem returning (src : (ln : Line).words = "return"::dst::tag::args) :
    appendStatement resolve records p ln = .ok
      {p with body:=(p.body.push {ln with content:="inject"::dst::Vive.SourceSlots.operandName tag::args}).push {ln with content:=["return","ok"]}} := by
  simp [appendStatement,src,pure,Except.pure]

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
