-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Invocation
import Vive.Compiler.Correspondence.Marked.Text

/-!
# Lexical execution of a family of owning declarations

A value definition interprets its own expressions, statements and
settlement. The trace supplies the raw reply at each requested call.
For a named source helper that reply must itself have a lexical
derivation. External operations have a supplied relation on the
request, reply, memory and provider state. A direct release applies
the value's disposition to the current memory.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned
open Core Reference Marked

structure Program where
  source : String → Option Expression.Source
  records : List Record

abbrev Supply (σ : Type) := String → Slots → Memory → σ → Bool → Slots → Memory → σ → Prop

/-- One definition, relative to its ordered replies. Any extra cells
in its initial frame are vacant. The returned slots include the
declaration's physical result lanes. -/
def ResultOf (p : Program) (name : String) (args : Slots) (calls : List Exchange) (ok : Bool) (slots : Slots) :=
  ∃ c, p.source name = some c ∧ ∃ meaning : Invocation.Meaning, meaning.Read c p.records ∧
    ∃ k, meaning.Conforms ⟨args ++ Array.replicate k none,calls⟩ (.returned ok slots)

inductive Effects (p : Program) (supplied : Supply σ) : Memory → σ → List Exchange → Memory → σ → Prop where
  | nil : Effects p supplied m h [] m h
  | helper (local_ : ResultOf p name args children ok slots)
      (called : Effects p supplied m h children next u) (later : Effects p supplied next u rest n k) :
      Effects p supplied m h (⟨.procedure name,args,ok,slots⟩ :: rest) n k
  | external (outside : p.source name = none) (ran : supplied name args m h ok slots next u)
      (later : Effects p supplied next u rest n k) :
      Effects p supplied m h (⟨.procedure name,args,ok,slots⟩ :: rest) n k
  | text (same : equalText m x y = some bit) (later : Effects p supplied m h rest n k) :
      Effects p supplied m h (Exchange.textEq x y bit :: rest) n k
  | release (later : Effects p supplied (Reference.release v m) h rest n k) :
      Effects p supplied m h (Exchange.release (some v) :: rest) n k

def Produces (p : Program) (supplied : Supply σ) : Supply σ := fun name args m h ok slots n k =>
  ∃ trace, ResultOf p name args trace ok slots ∧ Effects p supplied m h trace n k

def Responds (p : Program) (supplied : Supply σ) : Supply σ := fun name args m h ok slots n k =>
  match p.source name with
  | none => supplied name args m h ok slots n k
  | some _ => Produces p supplied name args m h ok slots n k

theorem Effects.answer (seen : Effects p supplied m h (⟨.procedure name,args,ok,slots⟩ :: tail) final state) :
    ∃ n k, Responds p supplied name args m h ok slots n k ∧ Effects p supplied n k tail final state := by
  cases seen with
  | helper own run rest =>
    have ⟨_,src,_⟩ := own
    exact ⟨_,_,by simp only [Responds,src]; exact ⟨_,own,run⟩,rest⟩
  | external outside run rest =>
    exact ⟨_,_,by simpa [Responds,outside] using run,rest⟩

theorem Effects.textDecision (seen : Effects p supplied m h (Exchange.textEq x y bit :: tail) n k) :
    equalText m x y = some bit ∧ Effects p supplied m h tail n k := by
  cases seen
  exact ⟨by assumption,by assumption⟩

theorem Effects.sequence (seen : Effects p supplied m h (xs ++ ys) n k) :
    ∃ mid host, Effects p supplied m h xs mid host ∧ Effects p supplied mid host ys n k := by
  induction xs generalizing m h with
  | nil => exact ⟨m,h,.nil,seen⟩
  | cons e xs ih =>
    cases seen with
    | helper own called later =>
      obtain ⟨_,_,first,rest⟩ := ih later
      exact ⟨_,_,.helper own called first,rest⟩
    | external outside run later =>
      obtain ⟨_,_,first,rest⟩ := ih later
      exact ⟨_,_,.external outside run first,rest⟩
    | text eq later =>
      obtain ⟨_,_,first,rest⟩ := ih later
      exact ⟨_,_,.text eq first,rest⟩
    | release later =>
      obtain ⟨_,_,first,rest⟩ := ih later
      exact ⟨_,_,.release first,rest⟩

end Vive.Compiler.Correspondence.Lexical.Owned

