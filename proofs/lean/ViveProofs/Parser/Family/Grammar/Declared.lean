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

private theorem headSyntax (valid : Schema g) (h : Signature kind assembly s pair t)
    (source : LabelStream s.tokens) :
    Syntax g (ref "template-head") (advance s) t := by
  obtain ⟨⟨_,id⟩,_,ns⟩ := h
  have word_ := Syntax.lexical (g:=g) (source (advance s) rfl id)
  unfold Declared.FormalList at ns
  split at ns
  next left =>
    have prefix_ : Syntax g head (advance s) t :=
      word_.seq ((Syntax.literal left).seq (optional_names valid ns))
    exact prefix_.grant (valid.forms _ _ (by simp [named]))
  next =>
    exact (word_.seq (plain_names valid ns)).grant (valid.forms _ _ (by simp [named]))

theorem signature (valid : Schema g) (h : Signature kind assembly s pair t)
    (source : LabelStream s.tokens) :
    Syntax g (ref (definitionName kind)) s t := by
  have hd := headSyntax valid h source
  have tag := Syntax.literal (g:=g) h.1.1
  have shape : Syntax g (bareDefinition kind) s t := by
    cases kind
    · exact tag.seq hd
    · exact Syntax.absent.seq (tag.seq (hd.seq Syntax.absent))
  exact (Syntax.absent.seq shape).grant (valid.forms _ (definition kind) (by cases kind <;> simp [named]))

theorem defined (valid : Schema g) (h : Declared.Definition kind assembly exported s pair t)
    (source : LabelStream s.tokens) (allowed : assembly → kind) : Syntax g (ref (definitionName kind)) s t := by
  obtain ⟨a,visible,start,flag,u,first,suffix⟩ := h
  have vis : Syntax g (.optional (.literal "pub")) s a := by
    cases exported
    · cases visible; exact Syntax.absent
    · rw [←visible.2]; exact (Syntax.literal visible.1).present
  have labels : LabelStream a.tokens := by rw [vis.1]; exact source
  cases kind
  · have no : assembly = false := by cases assembly <;> simp_all
    rw [no] at flag
    cases flag
    rw [←suffix.2]
    have shape : Syntax g (definition false) s u :=
      vis.seq ((Syntax.literal first.1.1).seq (headSyntax valid first labels))
    exact shape.grant (valid.forms _ _ (by simp [named]))
  · have mark : Syntax g (.optional (.literal "asm")) a start := by
      cases assembly
      · cases flag; exact Syntax.absent
      · rw [←flag.2]; exact (Syntax.literal flag.1).present
    have body_ : LabelStream start.tokens := by rw [mark.1]; exact labels
    have added : Syntax g (.optional locals) u t := by
      unfold Declared.Suffix at suffix
      split at suffix
      · rename_i present
        obtain ⟨_,_,keys,_⟩ := suffix
        obtain ⟨_,name_,tail⟩ := local_names valid keys
        exact ((Syntax.literal (beq_iff_eq.mp (Bool.and_eq_true_iff.mp present).2)).seq (name_.seq tail)).present
      · rw [←suffix.2]; exact Syntax.absent
    have shape : Syntax g (definition true) s t :=
      vis.seq (mark.seq ((Syntax.literal first.1.1).seq ((headSyntax valid first body_).seq added)))
    exact shape.grant (valid.forms _ _ (by simp [named]))

private theorem operands (valid : Schema g) (h : Declared.Supplied origin params s xs t) :
    Syntax g (ref "template-arguments") s t := by
  obtain ⟨v,arranged,end_⟩ := h
  obtain ⟨_,_,_,cells⟩ := arranged.raw
  by_cases left : Declared.paren params origin s = true
  · simp [Declared.opening,left,Required] at cells end_
    obtain ⟨close,rfl⟩ := end_
    have args : Syntax g arguments s (advance v) :=
      (Syntax.literal (Declared.paren_token left)).seq ((actuals valid cells).seq (Syntax.literal close))
    exact args.grant (valid.forms _ _ (by simp [named]))
  · simp [Declared.opening,Bool.eq_false_iff.mpr left,Required] at cells end_
    subst t
    exact (plain_actuals valid cells).grant (valid.forms _ _ (by simp [named]))

theorem invocation (valid : Schema g) (h : Declared.Application origin fs kind s out t)
    (source : LabelStream s.tokens) :
    Syntax g (ref (useName kind)) s t := by
  obtain ⟨tag,_,_,⟨id,_,fields,_⟩,_,_,_,_,args,_⟩ := h
  have name_ := Syntax.lexical (g:=g) (source (advance s) rfl id)
  have tail := CatalogFields.grammar (g:=g) fields source
  have body : Syntax g templateUse (advance s) t := name_.seq (tail.seq (operands valid args))
  have shape : Syntax g (use kind) s t := (Syntax.literal tag).seq (body.grant (valid.forms _ _ (by simp [named])))
  exact shape.grant (valid.forms _ _ (by cases kind <;> simp [named]))

theorem whole (h : Syntax g rule {path,tokens:=ts} t) (last : t.pos+1=ts.size) :
    Derives g vocabulary rule ts.toList.dropLast := by
  have pos : t.pos = ts.size-1 := by omega
  have end_ : t.pos ≤ ts.size := by omega
  simpa [pos,List.dropLast_eq_take] using h.slice end_

theorem header_syntax (valid : Schema g) (h : readLine (header kind) path text n = .ok pair) :
    ∃ ts, Scanned path text n ts ∧ Whole (Signature kind false) path ts pair ∧
      Derives g vocabulary (ref (definitionName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,sig,end_⟩ := Declared.header_iff.mp h
  exact ⟨ts,scan,⟨t,sig,end_⟩,whole (signature valid sig (input scan).labels) end_⟩

theorem definition_syntax (valid : Schema g) (h : Declared.Document (Declared.Definition kind assembly exported) path text n out)
    (allowed : assembly → kind) :
    ∃ ts, Scanned path text n ts ∧ Whole (Declared.Definition kind assembly exported) path ts out ∧
      Derives g vocabulary (ref (definitionName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,defn,end_⟩ := h
  exact ⟨ts,scan,⟨t,defn,end_⟩,whole (defined valid defn (input scan).labels allowed) end_⟩

theorem application_syntax (valid : Schema g) (h : application path text n fs kind = .ok out) :
    ∃ ts, Scanned path text n ts ∧ Whole (UseSpec fs kind) path ts out ∧
      Derives g vocabulary (ref (useName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,call,end_⟩ := Declared.application_iff.mp h
  exact ⟨ts,scan,⟨t,call,end_⟩,whole (invocation valid call (input scan).labels) end_⟩

end Form

end ViveProofs.Parser.Family
