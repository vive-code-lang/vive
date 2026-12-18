-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Logical
import ViveProofs.CoreSyntax.Import.Stream
import ViveProofs.Grammar.Lexer.Scanning

/-! A declaration starts on its authored row. An open parenthesis
    selects a continuation with the same maximal spans as an import. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source.Rows (Row Cursor)
open Vive.Source.Headers (Context dimensionTokens)
open Vive.Core.Result (bind_ok)

def Continuation (text : String) (r : Row) (head full : Array Vive.Surface.Token) :=
  let depth := head.foldl (fun n t => Vive.Surface.Frame.Logical.Rows.depthAfter t.text n) 0 (start := 2)
  if depth = 0 ∨ text.utf8ByteSize ≤ r.after.byte then full = head
  else ∃ tail more stop, Text.Suffix text r.after.byte tail ∧
    Import.Scanned r.after.byte (.atPosition (r.number+1) 1) depth tail #[] more stop ∧ full = head.pop ++ more

theorem continuation_iff (row : File.Authored text r) :
    Vive.Source.Rows.continued path r head = .ok full ↔ Continuation text r head full := by
  unfold Vive.Source.Rows.continued Continuation
  simp only [row.source,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  split
  · simp [pure,Except.pure,eq_comm]
  rename_i live
  simp only [pure_bind]
  obtain ⟨tail,start⟩ := row.after (by simp only [Row.after] at live; omega)
  constructor
  · intro run
    obtain ⟨⟨more,stop⟩,read,done⟩ := bind_ok run
    cases done
    exact ⟨tail,more,stop,start,Import.scanned start read,rfl⟩
  · rintro ⟨_,more,stop,begin_,scan,rfl⟩
    rw [(Import.rowTokens_iff begin_).mpr scan]
    rfl

def Spelling (text : String) (ctx : Context) (r : Row) (full : Array Vive.Surface.Token) :=
  ∃ head, Grammar.Lexer.Scan ctx.path (.atPosition r.number 1) r.slice.toString.toList (.ok head.toList) ∧
    Continuation text r head full

theorem spelling_iff (row : File.Authored text r) :
    (ctx : Context).spelling r = .ok ts ↔ Spelling text ctx r ts := by
  simp only [Context.spelling,Spelling,Header.bind_iff,Grammar.Lexer.lex_ok_iff,continuation_iff row]

theorem tokens_iff (row : File.Authored text r) :
    (ctx : Context).tokens r = .ok ts ↔
      ∃ head full, Grammar.Lexer.Scan ctx.path (.atPosition r.number 1) r.slice.toString.toList (.ok head.toList) ∧
        Continuation text r head full ∧ ts = if ctx.types.isEmpty then ctx.authored full else dimensionTokens ctx.types (ctx.authored full) := by
  constructor
  · intro run
    obtain ⟨full,read,done⟩ := bind_ok run
    obtain ⟨head,first,more⟩ := (spelling_iff row).mp read
    exact ⟨head,full,first,more,(Except.ok.inj done).symm⟩
  · rintro ⟨head,full,first,more,rfl⟩
    unfold Context.tokens
    rw [(spelling_iff row).mpr ⟨head,first,more⟩]
    rfl

end ViveProofs.CoreSyntax.Headers
