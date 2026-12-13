-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except
import ViveProofs.Parser.Headers.Preparation
import ViveProofs.Parser.Headers.Finished
import ViveProofs.Parser.Headers.Substitution
import ViveProofs.Parser.Headers.Defaults

/-! Complete source relation for a logical procedure. Preparation
    identifies the provider, progress and arithmetic annotations;
    substitution resolves the declared signature and its qualifier;
    the normalized token sequence supplies the checked procedure. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Token Cursor lex)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Header Signatures headerCursor headerDefaults parseTokens header)

def Tokens (path : String) (file : Option String) (ts : Array Token) (table : Signatures)
    (defaults : PlaceTypes) (qualifier : String) (out : Header) (shared : Array Token := #[])
    (types? : Option (Vive.Surface.Site → String → String) := none) :=
  ∃ prep, Preparation path ts prep ∧ ∃ norm, Substituted prep.tokens table defaults qualifier norm ∧
    ∃ h t, Procedure (exported ts) file (headerDefaults prep.tokens table defaults)
      (headerCursor path (Vive.Surface.Frame.Logical.InputGroup.prepend shared norm) types?) h t ∧
      Finished prep {h with headers := ⟨table,defaults⟩} out

theorem parseTokens_iff : parseTokens path file ts table defaults qualifier shared types? = .ok result ↔
    Tokens path file ts table defaults qualifier result shared types? := by
  simp only [parseTokens,except_bind_ok_iff,Prod.exists,finish_iff,prepare_iff,substituted_iff,
    parseHeader_iff,finished_iff,Tokens,exported]

theorem Tokens.headers (h : Tokens path file ts table defaults qualifier out shared types?) :
    out.headers = ⟨table,defaults⟩ := by
  obtain ⟨_,_,_,_,_,_,_,done⟩ := h
  cases done <;> rfl

theorem Tokens.unique (a : Tokens path file ts table defaults qualifier x) (b : Tokens path file ts table defaults qualifier y) :
    x = y := Except.ok.inj ((parseTokens_iff.mpr a).symm.trans (parseTokens_iff.mpr b))

theorem Tokens.procedure (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ q, out.declaration.procedure = some q ∧ out.declaration.header.file = file := by
  obtain ⟨_,_,_,_,_,_,proc,posted⟩ := h
  obtain ⟨_,yes,source,_,_⟩ := proc.procedure
  exact ⟨_,posted.keeps.1.trans yes,posted.site.1.trans source⟩

def Checked (defaults : PlaceTypes) (h : Header) :=
  ∃ q, h.declaration.procedure = some q ∧
    ((h.inputs = [] ∧ h.outputs = [] ∧ h.failure = [] ∧ h.expression = #[]) ∨
      ∃ ps u v, Declared defaults u ps v ∧ Legal (ps.schema defaults) ∧
        h.inputs = (ps.schema defaults).inputs ∧ h.outputs = ps.outputs ∧ h.failure = ps.failure.map Prod.fst ∧
        q.frame.logical = some (contract ps))

theorem Tokens.checked (h : Tokens path file ts table defaults qualifier out shared types?) :
    ∃ prep, Preparation path ts prep ∧ Checked (headerDefaults prep.tokens table defaults) out := by
  obtain ⟨prep,valid,_,_,_,_,proc,posted⟩ := h
  refine ⟨prep,valid,?_⟩
  obtain ⟨p,i,o,e,expr⟩ := posted.keeps
  unfold Checked
  rw [p,i,o,e,expr]
  exact proc.contract

def Source (path : String) (file : Option String) (line : Nat) (text : String) (table : Signatures)
    (defaults : PlaceTypes) (qualifier : String) (out : Header) :=
  ∃ ts, Scanned path line text ts ∧ Tokens path file ts table defaults qualifier out

theorem header_iff : header path file line text table defaults qualifier = .ok h ↔
    Source path file line text table defaults qualifier h := by
  simp only [header,except_bind_ok_iff,Grammar.Lexer.lex_ok_iff,parseTokens_iff,Source,Scanned]

theorem Source.checked (h : Source path file line text table defaults qualifier out) :
    ∃ ts prep, Scanned path line text ts ∧ Preparation path ts prep ∧ Checked (headerDefaults prep.tokens table defaults) out := by
  obtain ⟨ts,scan,tokens⟩ := h
  obtain ⟨prep,valid,read⟩ := tokens.checked
  exact ⟨ts,prep,scan,valid,read⟩

theorem Source.unique (x : Source path file line text table defaults qualifier a)
    (y : Source path file line text table defaults qualifier b) : a = b :=
  Except.ok.inj ((header_iff.mpr x).symm.trans (header_iff.mpr y))

end ViveProofs.Parser.Headers
