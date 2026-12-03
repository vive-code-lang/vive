-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Provider
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Parser.Operands.Reader

/-! The first equals sign introduces the C symbol. Optional callback
    and effect clauses follow it, each retaining a compound operand. -/
namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (callback effect providerSuffix cBinding?)
open Operands (Operand)
open Grammar.Lexical (Name)

inductive Callback (s : Cursor) : List String → Cursor → Prop
  | none_ (no : (token s).text ≠ "via") : Callback s [] s
  | named (kw : (token s).text = "via") (cb : Operand ["effect","nowait","<eof>"] (advance s) n t) :
      Callback s ["via",n] t

theorem callback_iff : Reads callback s words t ↔ Callback s words t := by
  simp [callback,accept_bind,Operands.operand_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,cb,rfl⟩)
    · exact .none_ no
    · exact .named kw cb
  · intro h
    cases h with
    | none_ no => exact .inl ⟨no,rfl,rfl⟩
    | named kw cb => exact .inr ⟨kw,_,cb,rfl⟩

inductive Effect (s : Cursor) : List String → Cursor → Prop
  | absent (end_ : (token s).text = "<eof>") : Effect s [] (advance s)
  | given (kind : (token s).text = "effect" ∨ (token s).text = "nowait") (area : Operand ["<eof>"] (advance s) cap t) :
      Effect s [(token s).text,cap] t

theorem effect_iff : Reads effect s words t ↔ Effect s words t := by
  simp [effect,reads_ite,Operands.operand_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨kind,_,area,rfl⟩ | ⟨_,_,end_,rfl,rfl⟩)
    · exact .given kind area
    · exact .absent end_
  · intro h
    cases h with
    | absent end_ => exact .inr ⟨by simp [end_],by simp [end_],end_,rfl,rfl⟩
    | given kind area => exact .inl ⟨kind,_,area,rfl⟩

def Suffix (s : Cursor) (words : List String) (t : Cursor) :=
  ∃ cb u, Callback s cb u ∧ ∃ mark, Effect u mark t ∧ cb ++ mark = words

theorem suffix_iff : Reads providerSuffix s words t ↔ Suffix s words t := by
  simp [providerSuffix,callback_iff,effect_iff,Suffix]

def Assignment (ts : Array Token) (i : Nat) :=
  ∃ here : i < ts.size, ts[i].text = "=" ∧ ∀ j (prior : j < i), (ts[j]'(Nat.lt_trans prior here)).text ≠ "="

theorem assignment_iff : ts.findIdx? (fun (t : Token) => t.text == "=") = some i ↔ Assignment ts i := by
  simp only [Array.findIdx?_eq_some_iff_getElem,Assignment,beq_iff_eq]

def Binding (ts : Array Token) (i : Nat) (n : Token) :=
  Assignment ts i ∧ ts[i+1]? = some n ∧ Name n.text false

theorem binding_iff : cBinding? ts = some (i,n) ↔ Binding ts i n := by
  have opt {α β : Type} (a : Option α) (f : α → Option β) (b : β) :
    a.bind f = some b ↔ ∃ x, a = some x ∧ f x = some b := by cases a <;> simp
  unfold cBinding? Binding
  simp [←assignment_iff,←Grammar.Lexical.name_iff,opt,and_assoc]
  constructor
  · rintro ⟨_,found,_,name,ok,rfl,rfl⟩; exact ⟨found,name,ok⟩
  · rintro ⟨found,name,ok⟩; exact ⟨_,found,_,name,ok,rfl,rfl⟩

theorem Binding.unique (a : Binding ts i x) (b : Binding ts j y) : i = j ∧ x = y :=
  Prod.mk.inj (Option.some.inj ((binding_iff.mpr a).symm.trans (binding_iff.mpr b)))

end ViveProofs.Parser.Headers.External
