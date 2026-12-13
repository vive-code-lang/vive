-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Grammar.Names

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

private theorem headSyntax (valid : Schema g) (src : Input s) (h : Signature kind s pair t) :
    Syntax g (ref "template-head") (advance s) t := by
  obtain ⟨⟨_,id⟩,_,ns⟩ := h
  have word_ := Syntax.ident (g:=g) (src.plain.advance _ id)
  unfold Declared.FormalList at ns
  split at ns
  next left =>
    have prefix_ : Syntax g head (advance s) t :=
      word_.seq ((Syntax.literal left).seq (optional_names valid src.advance.advance.advance ns))
    exact prefix_.grant (valid.forms _ _ (by simp [named]))
  next =>
    exact (word_.seq (plain_names valid src.advance.advance ns)).grant (valid.forms _ _ (by simp [named]))

theorem signature (valid : Schema g) (src : Input s) (h : Signature kind s pair t) :
    Syntax g (ref (definitionName kind)) s t := by
  have hd := headSyntax valid src h
  have tag := Syntax.literal (g:=g) h.1.1
  have shape : Syntax g (definition kind) s t := by
    cases kind
    · exact tag.seq hd
    · exact Syntax.absent.seq (tag.seq (hd.seq Syntax.absent))
  exact shape.grant (valid.forms _ _ (by cases kind <;> simp [named]))

theorem defined (valid : Schema g) (src : Input s) (h : Declared.Definition kind assembly s pair t)
    (allowed : assembly → kind) : Syntax g (ref (definitionName kind)) s t := by
  obtain ⟨start,flag,u,first,suffix⟩ := h
  cases kind
  · have no : assembly = false := by cases assembly <;> simp_all
    rw [no] at flag
    cases flag
    rw [←suffix.2]
    exact signature valid src first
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
        obtain ⟨_,name_,tail⟩ := local_names valid (from_.span first.span).advance.plain keys
        exact ((Syntax.literal (beq_iff_eq.mp (Bool.and_eq_true_iff.mp present).2)).seq (name_.seq tail)).present
      · rw [←suffix.2]; exact Syntax.absent
    have shape : Syntax g (definition true) s t :=
      mark.seq ((Syntax.literal first.1.1).seq ((headSyntax valid from_ first).seq added))
    exact shape.grant (valid.forms _ _ (by simp [named]))

private theorem operands (valid : Schema g) (raw : Input s) (h : Declared.Supplied origin params s xs t policy) :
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

private theorem arithmeticSyntax (valid : Schema g) (h : Headers.ArithmeticPolicy s m t) :
    Syntax g (ref "arithmetic-mode") s t := by
  obtain ⟨word_,rfl⟩ := h
  have op : Syntax g (.alt (.literal "checked") (.alt (.literal "wrapping") (.literal "trap"))) s (advance s) := by
    unfold Vive.Source.ArithmeticMode.read? at word_
    split at word_
    · exact (Syntax.literal (by assumption)).left
    · exact (Syntax.literal (by assumption)).left.right
    · exact (Syntax.literal (by assumption)).right.right
    · cases word_
  have suffix_ : Syntax g (.optional (.literal "ambient")) (advance s)
      (if (token (advance s)).text == "ambient" then advance (advance s) else advance s) := by
    split
    next h => exact (Syntax.literal (beq_iff_eq.mp h)).present
    next => exact Syntax.absent
  exact (op.seq suffix_).grant (valid.forms _ arithmeticMode (by simp [named]))

theorem invocation (valid : Schema g) (raw : Input s) (h : Declared.Application origin fs kind s out t) :
    Syntax g (ref (invocationName kind (Declared.short kind s))) s t := by
  obtain ⟨⟨tag,id⟩,_,_,_,_,end_,args,tail,_⟩ := h
  have input_ := raw.span (Declared.first_span (kind:=kind))
  have name_ := Syntax.ident (g:=g) (input_.plain _ id)
  have cells := operands valid input_.advance args
  unfold invocationName
  by_cases p : Declared.requested kind s
  · have head_ : kind = false ∧ (token s).text = "defaults" := by simpa [Declared.requested] using p
    obtain ⟨rfl,start_⟩ := head_
    simp only [Declared.short,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    simp only [Declared.introValid,Declared.first,Declared.short,Bool.false_and,Bool.false_eq_true,false_or,Declared.lead,Declared.keyword,Declared.Tail,p,↓reduceIte] at tag name_ cells tail
    have mode : Syntax g (.optional (ref "arithmetic-mode")) end_ t := by
      split at tail
      · obtain ⟨_,_,_,rfl⟩ := tail
        exact Syntax.absent
      · obtain ⟨_,m,_⟩ := tail
        exact (arithmeticSyntax valid m).present
    have shape : Syntax g familyPolicy s t :=
      (Syntax.literal start_).seq ((Syntax.literal tag).seq (name_.seq (cells.seq mode)))
    exact shape.grant (valid.forms _ _ (by simp [named]))
  · simp only [Declared.Tail,p,↓reduceIte] at tail
    obtain ⟨_,rfl⟩ := tail
    by_cases q : Declared.short kind s
    · simp only [q,↓reduceIte]
      simp only [Declared.first,q,↓reduceIte] at name_ cells
      have shape : Syntax g templateUse s end_ := name_.seq cells
      exact shape.grant (valid.forms _ _ (by simp [named]))
    · simp only [q,↓reduceIte]
      have keyword := Or.resolve_left tag q
      simp only [Declared.first,q,Declared.lead,Declared.keyword,p,↓reduceIte] at keyword name_ cells
      have body : Syntax g templateUse (advance s) end_ := name_.seq cells
      have shape : Syntax g (use kind) s end_ := by
        cases kind with
        | false => exact (Syntax.literal keyword).seq body
        | true => exact (Syntax.literal keyword).seq (body.grant (valid.forms _ _ (by simp [named])))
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
  exact ⟨ts,scan,⟨t,sig,end_⟩,whole (signature valid (input scan) sig) end_⟩

theorem definition_syntax (valid : Schema g) (h : Declared.Document (Declared.Definition kind assembly) path text n out)
    (allowed : assembly → kind) :
    ∃ ts, Scanned path text n ts ∧ Whole (Declared.Definition kind assembly) path ts out ∧
      Derives g vocabulary (ref (definitionName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,defn,end_⟩ := h
  exact ⟨ts,scan,⟨t,defn,end_⟩,whole (defined valid (input scan) defn allowed) end_⟩

theorem application_syntax (valid : Schema g) (h : application path text n fs kind = .ok out) :
    ∃ ts, Scanned path text n ts ∧ Whole (UseSpec fs kind) path ts out ∧
      Derives g vocabulary (ref (invocationName kind (Declared.short kind {path,tokens:=ts}))) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,call,end_⟩ := Declared.application_iff.mp h
  exact ⟨ts,scan,⟨t,call,end_⟩,whole (invocation valid (input scan) call) end_⟩

end Form

end ViveProofs.Parser.Family
