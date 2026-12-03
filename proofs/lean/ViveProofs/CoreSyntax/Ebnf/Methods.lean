-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.ProcedureLine

/-! Recover a complete grouped method header from the production
    reader. Conversely a derivation with canonical clause boundaries
    and a declaration name can be read by the production parser. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Source (Declaration Procedure)
open Vive.Core (declaredProc)
open ProcedureLine (visibility)
open Grammar.Rule (ref)

def MethodPrefix (words : List String) :=
  ∃ hidden tail, words = visibility hidden ++ "method" :: tail

def methodStart (words : List String) :=
  words.head? == some "method" || (words.head? == some "private" && words.tail.head? == some "method")

theorem methodStart_iff (ws : List String) : methodStart ws ↔ MethodPrefix ws := by
  constructor
  · intro h
    cases ws with
    | nil => contradiction
    | cons x xs =>
      simp only [methodStart,List.head?_cons,List.tail_cons,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at h
      rcases h with rfl | ⟨rfl,tail⟩
      · exact ⟨false,xs,rfl⟩
      · cases xs with
        | nil => contradiction
        | cons y ys => cases Option.some.inj tail; exact ⟨true,ys,rfl⟩
  · rintro ⟨hidden,tail,rfl⟩
    cases hidden <;> simp [methodStart,visibility]

private theorem strip (eq : d.header.words = visibility hidden ++ "method" :: tail) :
    Declaration.words d = "method" :: tail := by
  cases hidden <;> simp [Declaration.words,eq,visibility]

theorem method_line (d : Declaration) :
    MethodPrefix d.header.words ∧ d.parseProcedure = .ok p ↔
      ∃ line : ProcedureLine, line.words "method" = d.header.words ∧ line.args.canonical ∧ line.frame p := by
  constructor
  · rintro ⟨⟨hidden,tail,head⟩,read⟩
    have h := strip head
    obtain ⟨safe,body,first,fr⟩ := (Header.ordinary_iff (d := d) (by simp [h])).mp read
    simp [Header.Head,h] at first
    obtain ⟨args,canon,form,rfl⟩ := Segments.frame_iff.mp fr
    refine ⟨⟨hidden,p.name,p.cold,safe,args⟩,?_,canon,rfl,rfl,form⟩
    simp [ProcedureLine.words,ProcedureLine.start,head,first]
  · rintro ⟨line,eq,canon,name,cold,form⟩
    have shape : d.header.words = visibility line.hidden ++ "method" :: p.name ::
        (Header.modifiers p.cold line.deadlockFree ++ line.args.words) := by
      simp [← eq,ProcedureLine.words,ProcedureLine.start,name,cold]
    have h := strip shape
    refine ⟨⟨_,_,shape⟩,(Header.ordinary_iff (d := d) (by simp [h])).mpr ?_⟩
    exact ⟨line.deadlockFree,_,.inr (.inl h),Segments.frame canon form⟩

namespace MethodRules

def Checked (g : Grammar.Rules) (ws : List String) (p : Procedure) (n : Vive.Core.ProcedureName) :=
  ∃ line : ProcedureLine, line.words "method" = ws ∧ line.args.canonical ∧ line.frame p ∧
    Types.Declaration p.name n ∧ Grouped g (ref "storage-method") (line.groups "method")

theorem checked_iff (link : MethodRules g) (d : Declaration) :
    MethodPrefix d.header.words ∧ d.parseProcedure = .ok p ∧ declaredProc p.name = .ok n ↔
      Checked g d.header.words p n := by
  rw [← and_assoc,method_line,Types.declaredProc_iff]
  constructor
  · rintro ⟨⟨line,src,canon,frm⟩,decl⟩
    exact ⟨line,src,canon,frm,decl,(link.method_form line).mpr
      ⟨.inr ⟨_,frm.1.symm ▸ decl⟩,p.frame,frm.2.2⟩⟩
  · rintro ⟨line,src,canon,frm,decl,_⟩
    exact ⟨⟨line,src,canon,frm⟩,decl⟩

theorem method_iff (link : MethodRules g) (d : Declaration) :
    (MethodPrefix d.header.words ∧ ∃ p n, d.parseProcedure = .ok p ∧ declaredProc p.name = .ok n) ↔
    ∃ line : ProcedureLine, line.words "method" = d.header.words ∧ line.args.canonical ∧
      (∃ n, Types.Declaration line.name n) ∧ Grouped g (ref "storage-method") (line.groups "method") := by
  constructor
  · rintro ⟨pre,p,n,read,decl⟩
    obtain ⟨line,src,canon,frm,name,g⟩ := (link.checked_iff d).mp ⟨pre,read,decl⟩
    exact ⟨line,src,canon,⟨_,frm.1.symm ▸ name⟩,g⟩
  · rintro ⟨line,src,canon,⟨n,decl⟩,deriv⟩
    obtain ⟨_,fr,fields⟩ := (link.method_form line).mp deriv
    let p := Procedure.mk line.name fr line.cold
    have h : Checked g d.header.words p n := ⟨line,src,canon,⟨rfl,rfl,fields⟩,decl,deriv⟩
    obtain ⟨pre,read,name⟩ := (link.checked_iff d).mpr h
    exact ⟨pre,p,n,read,name⟩

end MethodRules
end ViveProofs.CoreSyntax.Ebnf
