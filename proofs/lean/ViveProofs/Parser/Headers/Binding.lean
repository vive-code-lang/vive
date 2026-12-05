-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Provider
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Declarations.Lists

/-! The first equals sign introduces the C symbol. An optional C
    signature precedes the callback and effect clauses. -/
namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (cInput cABI callback effect providerSuffix cBinding?)
open Operands (Operand)
open Grammar.Lexical (Name)

def Pointer (s : Cursor) (kind word : String) (t : Cursor) :=
  Vive.Core.Foreign.isCBase (token s).text ∧ (token (advance s)).text = "*" ∧
    advance (advance s) = t ∧ kind ++ (token s).text ++ ">" = word

def Input (s : Cursor) (word : String) (t : Cursor) :=
  if (token s).text = "_" ∧ (token (advance s)).text ≠ "*" then "arg" = word ∧ advance s = t
  else if (token s).text = "const" then Pointer (advance s) "cptr<" word t
  else if (token s).text = "len" ∧ (token (advance s)).text = ":" then Pointer (advance (advance s)) "lenptr<" word t
  else Pointer s "ptr<" word t

theorem input_iff : Reads cInput s word t ↔ Input s word t := by
  by_cases len : (token s).text = "len"
  · by_cases colon : (token (advance s)).text = ":" <;>
      simp [cInput,cInput.pointer,accept_bind,reads_ite,Input,Pointer,len,colon,and_assoc,exists_and_left]
  by_cases arg : (token s).text = "_" <;> by_cases ro : (token s).text = "const" <;>
    by_cases star : (token (advance s)).text = "*" <;>
      simp [cInput,cInput.pointer,reads_ite,Input,Pointer,len,arg,ro,star,and_assoc,exists_and_left]

private theorem parens : Reads (Vive.Surface.Parser.parens cInput) s args t ↔
    Declarations.Parens Input s args.toList t := by
  rw [Declarations.parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => input_iff.mp),fun h => h.map (fun _ _ _ => input_iff.mpr)⟩

def Hints (s : Cursor) (args : Array String) (t : Cursor) :=
  if (token s).text = "(" then Declarations.Parens Input s args.toList t else #[] = args ∧ s = t

def ABI (s : Cursor) (words : List String) (t : Cursor) :=
  if (token s).text ∈ ["via","effect","nowait","<eof>"] then [] = words ∧ s = t
  else ∃ args u, Hints s args u ∧ (Vive.Core.Foreign.CResult.ofName? (token u).text).isSome ∧
    ["abi",(token u).text ++ (if args.isEmpty then "" else "<" ++ String.intercalate "," args.toList ++ ">")] = words ∧
    advance u = t

theorem abi_iff : Reads cABI s words t ↔ ABI s words t := by
  simp only [cABI,ABI,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left',List.contains_iff_mem]
  split
  · simp
  by_cases hints : (token s).text = "(" <;> simp [Hints,hints,parens,reads_ite,and_assoc,exists_and_left]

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
  ∃ abi v, ABI s abi v ∧ ∃ cb u, Callback v cb u ∧ ∃ mark, Effect u mark t ∧ cb ++ mark ++ abi = words

theorem suffix_iff : Reads providerSuffix s words t ↔ Suffix s words t := by
  simp [providerSuffix,abi_iff,callback_iff,effect_iff,Suffix]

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
