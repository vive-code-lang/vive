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

theorem signature (valid : Schema g) (plain : PlainNames s) (h : Signature kind s pair t) :
    Syntax g (ref (definitionName kind)) s t := by
  obtain ⟨⟨tag,id,left⟩,_,ns⟩ := h
  have word_ := Syntax.ident (g:=g) (plain.advance _ id)
  have prefix_ : Syntax g head (advance s) t :=
    word_.seq ((Syntax.literal left).seq (optional_names valid plain.advance.advance.advance ns))
  have shape : Syntax g (definition kind) s t :=
    (Syntax.literal tag).seq (prefix_.grant (valid.forms _ _ (by simp [named])))
  exact shape.grant (valid.forms _ _ (by cases kind <;> simp [named]))

theorem invocation (valid : Schema g) (raw : Input s) (h : UseSpec fs kind s out t) :
    Syntax g (ref (useName kind)) s t := by
  obtain ⟨⟨tag,id,left⟩,_,_,_,values,v,cells,_,close,rfl,_⟩ := h
  have word_ := Syntax.ident (g:=g) (raw.plain.advance _ id)
  have args : Syntax g arguments (advance (advance s)) (advance v) :=
    (Syntax.literal left).seq ((actuals valid raw.advance.advance.advance cells).seq (Syntax.literal close))
  have shape : Syntax g (use kind) s (advance v) :=
    (Syntax.literal tag).seq (word_.seq (args.grant (valid.forms _ _ (by simp [named]))))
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

theorem application_syntax (valid : Schema g) (h : application path text n fs kind = .ok out) :
    ∃ ts, Scanned path text n ts ∧ Whole (UseSpec fs kind) path ts out ∧
      Derives g vocabulary (ref (useName kind)) ts.toList.dropLast := by
  obtain ⟨ts,scan,t,call,end_⟩ := Declared.application_iff.mp h
  exact ⟨ts,scan,⟨t,call,end_⟩,whole (invocation valid (input scan) call) end_⟩

end Form

end ViveProofs.Parser.Family
