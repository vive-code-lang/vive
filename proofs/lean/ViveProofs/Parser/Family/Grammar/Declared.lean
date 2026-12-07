-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Names
import ViveProofs.Parser.Family.Grammar.Cell

/-! Every successfully parsed named family or fragment header and
    call derives its maintained EBNF production, using the exact
    tokens read by the production scanner. -/
namespace ViveProofs.Parser.Family
open Grammar (Derives)
open Grammar.Rule (ref)
open Grammar.Lexical (vocabulary)
open Vive.Surface.Frame.DeclarationFamily (readLine header application)
open Declared (Signature UseSpec Document)

namespace Form

private theorem headSyntax (valid : Schema g) (plain : PlainNames s) (h : Signature kind s pair t) :
    Syntax g (ref "template-head") (advance s) t := by
  obtain ⟨⟨_,id⟩,_,ns⟩ := h
  have word_ := Syntax.ident (g:=g) (plain.advance _ id)
  unfold Declared.FormalList at ns
  split at ns
  next left =>
    have prefix_ : Syntax g head (advance s) t :=
      word_.seq ((Syntax.literal left).seq (optional_names valid plain.advance.advance.advance ns))
    exact prefix_.grant (valid.forms _ _ (by simp [named]))
  next =>
    exact (word_.seq (plain_names valid plain.advance.advance ns)).grant (valid.forms _ _ (by simp [named]))

theorem signature (valid : Schema g) (plain : PlainNames s) (h : Signature kind s pair t) :
    Syntax g (ref (definitionName kind)) s t := by
  have hd := headSyntax valid plain h
  have tag := Syntax.literal (g:=g) h.1.1
  have shape : Syntax g (definition kind) s t := by
    cases kind
    · exact tag.seq hd
    · exact Syntax.absent.seq (tag.seq (hd.seq Syntax.absent))
  exact shape.grant (valid.forms _ _ (by cases kind <;> simp [named]))

private theorem localName (valid : Schema g) (src : Input s) (h : Declared.LocalName s k t) :
    Syntax g (ref "fragment-local") s t := by
  obtain ⟨left,id,_,right,rfl⟩ := h
  have key := Syntax.ident (g:=g) (src.plain.advance _ id)
  exact ((Syntax.literal left).seq (key.seq (Syntax.literal right))).grant (valid.forms _ braced (by simp [named]))

theorem defined (valid : Schema g) (src : Input s) (h : Declared.Definition kind assembly s pair t)
    (allowed : assembly → kind) : Syntax g (ref (definitionName kind)) s t := by
  obtain ⟨start,flag,u,first,suffix⟩ := h
  cases kind
  · have no : assembly = false := by cases assembly <;> simp_all
    rw [no] at flag
    cases flag
    rw [←suffix.2]
    exact signature valid src.plain first
  · have mark : Syntax g (.optional (.literal "asm")) s start := by
      cases assembly
      · cases flag; exact Syntax.absent
      · rw [←flag.2]; exact (Syntax.literal flag.1).present
    have from_ := src.span flag.span
    have added : Syntax g (.optional locals) u t := by
      unfold Declared.Suffix at suffix
      split at suffix
      · rename_i present
        obtain ⟨_,_,keys,_⟩ := suffix
        obtain ⟨_,name_,tail⟩ := series (localName valid) Declared.LocalName.span (from_.span first.span).advance keys
        exact ((Syntax.literal (beq_iff_eq.mp (Bool.and_eq_true_iff.mp present).2)).seq (name_.seq tail)).present
      · rw [←suffix.2]; exact Syntax.absent
    have shape : Syntax g (definition true) s t :=
      mark.seq ((Syntax.literal first.1.1).seq ((headSyntax valid from_.plain first).seq added))
    exact shape.grant (valid.forms _ _ (by simp [named]))

private theorem operands (valid : Schema g) (raw : Input s) (h : Declared.Supplied origin params s xs t) :
    Syntax g (ref "template-arguments") s t := by
  obtain ⟨v,arranged,end_⟩ := h
  obtain ⟨_,_,cells⟩ := arranged.raw
  by_cases left : (token s).text = "(" <;> simp [Declared.opening,Declared.paren,left,Required] at cells end_
  · obtain ⟨close,rfl⟩ := end_
    have args : Syntax g arguments s (advance v) :=
      (Syntax.literal left).seq ((actuals valid raw.advance cells).seq (Syntax.literal close))
    exact args.grant (valid.forms _ _ (by simp [named]))
  · have bare : ((token s).text == "(") = false := by simpa using left
    rw [bare] at cells
    subst t
    exact (plain_actuals valid raw cells).grant (valid.forms _ _ (by simp [named]))

theorem invocation (valid : Schema g) (raw : Input s) (h : Declared.Application origin fs kind s out t) :
    Syntax g (ref (useName kind)) s t := by
  obtain ⟨⟨tag,id⟩,_,_,_,_,args,_⟩ := h
  have word_ := Syntax.ident (g:=g) (raw.plain.advance _ id)
  have shape : Syntax g (use kind) s t :=
    (Syntax.literal tag).seq (word_.seq (operands valid raw.advance.advance args))
  exact shape.grant (valid.forms _ _ (by cases kind <;> simp [named]))

theorem whole (h : Syntax g rule {path,tokens:=ts} t) (last : t.pos+1=ts.size) :
    Derives g vocabulary rule ts.toList.dropLast := by
  have pos : t.pos = ts.size-1 := by omega
  have end_ : t.pos ≤ ts.size := by omega
  simpa [pos,List.dropLast_eq_take] using h.slice end_

theorem header_syntax (valid : Schema g) (h : readLine (header kind) path text n = .ok pair) :
    ∃ ts, Scanned path text n ts ∧ Whole (Signature kind) path ts pair ∧
      Derives g vocabulary (ref (definitionName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,sig,end_⟩ := Declared.header_iff.mp h
  exact ⟨ts,scan,⟨t,sig,end_⟩,whole (signature valid (input scan).plain sig) end_⟩

theorem definition_syntax (valid : Schema g) (h : Declared.Document (Declared.Definition kind assembly) path text n out)
    (allowed : assembly → kind) :
    ∃ ts, Scanned path text n ts ∧ Whole (Declared.Definition kind assembly) path ts out ∧
      Derives g vocabulary (ref (definitionName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,defn,end_⟩ := h
  exact ⟨ts,scan,⟨t,defn,end_⟩,whole (defined valid (input scan) defn allowed) end_⟩

theorem application_syntax (valid : Schema g) (h : application path text n fs kind = .ok out) :
    ∃ ts, Scanned path text n ts ∧ Whole (UseSpec fs kind) path ts out ∧
      Derives g vocabulary (ref (useName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,call,end_⟩ := Declared.application_iff.mp h
  exact ⟨ts,scan,⟨t,call,end_⟩,whole (invocation valid (input scan) call) end_⟩

end Form

end ViveProofs.Parser.Family
