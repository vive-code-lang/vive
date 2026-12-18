-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Provider
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Parser.Headers.Fields
import ViveProofs.Parser.Lists.Syntax

/-! The final equals sign introduces a symbol or an address. An optional C
    signature precedes the callback and effect clauses. -/
namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (cPointer cCell cInput functionHint inputLabel cABI callback effect providerTarget)
open Operands (TypeOperand)
open Grammar.Lexical (Name)

def Pointer (s : Cursor) (kind word : String) (t : Cursor) :=
  Vive.Core.Foreign.isCBase (token s).text ∧ (token (advance s)).text = "*" ∧
    advance (advance s) = t ∧ kind ++ (token s).text ++ ">" = word

def CPointer (s : Cursor) (word : String) (t : Cursor) :=
  if (token s).text = "const" then (token s).lexical ∧ Pointer (advance s) "cptr<" word t
  else Pointer s "ptr<" word t

private theorem pointer_iff : Reads (cPointer (token s)) (advance s) word t ↔ CPointer s word t := by
  by_cases ro : (token s).text = "const" <;>
    simp [cPointer,seqRight_eq_bind,reads_ite,CPointer,Pointer,ro,and_assoc,exists_and_left]

def Cell (s : Cursor) (word : String) (t : Cursor) :=
  ∃ ptr u, CPointer s ptr u ∧
    ((token u).text ≠ "*" ∧ (token s).text ≠ "const" ∧ (token s).text = word ∧ u = t ∨
     (token u).text = "*" ∧ ptr = word ∧ advance u = t)

private theorem cell_iff : Reads cCell s word t ↔ Cell s word t := by
  simp [cCell,Cell,accept_bind,reads_ite,pointer_iff,and_assoc,exists_and_left]

def Input (s : Cursor) (word : String) (t : Cursor) :=
  if (token s).text = "_" ∧ (token (advance s)).text ≠ "*" then (token s).lexical ∧ advance s = t ∧ "arg" = word
  else if (token (advance s)).text ≠ ":" then CPointer s word t
  else (token s).lexical ∧
    if (token s).text = "out" ∨ (token s).text = "inout" then
      ∃ cell u, Cell (advance (advance s)) cell u ∧
        ((token u).text ≠ "." ∧ (token s).text ++ "ptr<" ++ cell ++ ">" = word ∧ u = t ∨
         (token u).text = "." ∧ (token s).text = "out" ∧
           Vive.Core.Foreign.isCSymbol cell ∧ Vive.Core.Foreign.isCSymbol (token (advance u)).text ∧
           "outmember<" ++ cell ++ "," ++ (token (advance u)).text ++ ">" = word ∧ advance (advance u) = t)
    else if (token s).text = "fn" then
      let name := advance (advance s)
      Vive.Core.Foreign.isCSymbol (token name).text ∧ "fnptr<" ++ (token name).text ++ ">" = word ∧ advance name = t
    else if (token s).text = "len" then Pointer (advance (advance s)) "lenptr<" word t
    else (token s).text = "data" ∧ ∃ ptr, CPointer (advance (advance s)) ptr t ∧ "data<" ++ ptr ++ ">" = word

theorem input_iff : Reads cInput s word t ↔ Input s word t := by
  simp [cInput,Input,accept_bind,reads_ite,pointer_iff,cell_iff,Pointer,and_assoc,exists_and_left,-not_or]
  repeat' (split <;> simp_all [-not_or])

private theorem parens : Reads (Vive.Surface.Parser.parens cInput) s args t ↔
    Parens Input s args.toList t := by
  rw [parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => input_iff.mp),fun h => h.map (fun _ _ _ => input_iff.mpr)⟩

def Hints (s : Cursor) (args : Array String) (t : Cursor) :=
  if (token s).text = "(" then Parens Input s args.toList t else #[] = args ∧ s = t

def FunctionHint (mode : String) (s : Cursor) (hint : String) (t : Cursor) :=
  if mode = "nullable" ∨ mode = "nonnull" then
    (token s).text = "(" ∧ ∃ ptr u, CPointer (advance s) ptr u ∧
      (token u).text = ")" ∧ advance u = t ∧ "fn<" ++ ptr ++ ">" = hint
  else if mode = "value" ∧ (token s).text = "(" then
    Vive.Core.Foreign.isCBase (token (advance s)).text ∧ (token (advance (advance s))).text = ")" ∧
      advance (advance (advance s)) = t ∧ "fn<" ++ (token (advance s)).text ++ ">" = hint
  else "fn" = hint ∧ s = t

theorem function_iff {mode : String} : Reads (functionHint mode) s hint t ↔ FunctionHint mode s hint t := by
  by_cases ret : mode = "nullable" ∨ mode = "nonnull"
  · simp [functionHint,FunctionHint,ret,pointer_iff,and_assoc,exists_and_left]
  by_cases value : mode = "value" <;> by_cases scalar : (token s).text = "(" <;>
    simp [functionHint,FunctionHint,ret,value,scalar,reads_ite,accept_bind,and_assoc,exists_and_left]

def schema (mode : String) (inputs : List String) :=
  ["abi", mode ++ (if inputs.isEmpty then "" else "<" ++ String.intercalate "," inputs ++ ">")]

def Capture (s : Cursor) (name : String) (t : Cursor) :=
  ∃ parts, MemberPath s parts t ∧ String.intercalate "." parts = name

private theorem capture_iff : Reads inputLabel = Capture := by
  funext s name t
  apply propext
  simp [inputLabel,Capture,memberPath_iff,and_assoc,exists_and_left]

def ResultHint (mode : String) (inputs : List String) (s : Cursor) (words : List String) (t : Cursor) :=
  (mode = "end" ∧ (token s).text = "(" ∧ ∃ view u, Capture (advance s) view u ∧
    (token u).text = ")" ∧ advance u = t ∧ schema mode (view :: inputs) = words) ∨
  (mode ≠ "end" ∧ schema mode inputs = words ∧ s = t)

def ABI (address : Bool) (s : Cursor) (words : List String) (t : Cursor) :=
  if !address ∧ (token s).text ∈ ["via","effect","nowait","<eof>"] then [] = words ∧ s = t
  else ∃ args u, Hints s args u ∧ (token u).lexical ∧
    (token u).text ∈ ["end","value","zero","nonzero","nonnull","nullable","nonnegative","void","thread_local","global"] ∧
    if address then ∃ ptr v, FunctionHint (token u).text (advance u) ptr v ∧
      ResultHint (token u).text (ptr :: args.toList) v words t
    else ResultHint (token u).text args.toList (advance u) words t

private theorem result_iff :
    s ∈ ["end","value","zero","nonzero","nonnull","nullable","nonnegative","void","thread_local","global"] ↔
      s = "end" ∨ (Vive.Core.Foreign.CResult.ofName? s).isSome := by
  simp [Vive.Core.Foreign.CResult.ofName?,List.find?_isSome,Vive.Core.Foreign.CResult.spelling]
  simp only [eq_comm (b := s)]

theorem abi_iff : Reads (cABI address) s words t ↔ ABI address s words t := by
  simp only [cABI,ABI,result_iff,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left',
    List.contains_iff_mem,Bool.and_eq_true]
  split
  · simp
  by_cases hints : (token s).text = "(" <;> cases address <;>
    simp [Hints,hints,parens,function_iff,reads_ite,ResultHint,schema,capture_iff,and_assoc,exists_and_left]

inductive Callback (s : Cursor) : List String × Array Token → Cursor → Prop
  | none_ (no : (token s).text ≠ "via") : Callback s ([],#[]) s
  | named (kw : (token s).text = "via" ∧ (token s).lexical) (cb : TypeOperand ["(","effect","nowait","<eof>"] (advance s) n t)
      (no : (token t).text ≠ "(") : Callback s (["via",n],s.tokens.extract (s.pos+1) t.pos) t
  | bound (kw : (token s).text = "via" ∧ (token s).lexical) (cb : TypeOperand ["(","effect","nowait","<eof>"] (advance s) n u)
      (args : Parens Capture u names t) (some_ : names ≠ []) :
      Callback s (["via",n,"bind",String.intercalate "," names],s.tokens.extract (s.pos+1) u.pos) t

theorem callback_iff : Reads callback s words t ↔ Callback s words t := by
  simp [callback,reads_ite,Operands.typeOperand_iff,parens_iff,capture_iff,
    and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,lex,_,_,cb,rest⟩)
    · exact .none_ no
    rcases rest with ⟨_,names,_,args,some_,rfl,rfl⟩ | ⟨no,rfl,rfl⟩
    · exact .bound ⟨kw,lex⟩ cb args (by simpa using some_)
    · exact .named ⟨kw,lex⟩ cb no
  · intro h
    cases h with
    | none_ no => exact .inl ⟨no,rfl,rfl⟩
    | named kw cb no => exact .inr ⟨kw.1,kw.2,_,_,cb,.inr ⟨no,rfl,rfl⟩⟩
    | @bound name u names t kw cb args some_ =>
      have op : (token u).text = "(" := by cases args <;> assumption
      exact .inr ⟨kw.1,kw.2,_,_,cb,.inl ⟨op,names.toArray,_,args,by simpa using some_,rfl,rfl⟩⟩

inductive Effect (s : Cursor) : List String → Cursor → Prop
  | absent (end_ : (token s).text = "<eof>") : Effect s [] (advance s)
  | given (kind : (token s).text = "effect" ∨ (token s).text = "nowait") (lex : (token s).lexical)
      (area : TypeOperand ["<eof>"] (advance s) cap t) :
      Effect s [(token s).text,cap] t

theorem effect_iff : Reads effect s words t ↔ Effect s words t := by
  simp [effect,reads_ite,Operands.typeOperand_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨kind,lex,_,area,rfl⟩ | ⟨_,_,end_,rfl,rfl⟩)
    · exact .given kind lex area
    · exact .absent end_
  · intro h
    cases h with
    | absent end_ => exact .inr ⟨by simp [end_],by simp [end_],end_,rfl,rfl⟩
    | given kind lex area => exact .inl ⟨kind,lex,_,area,rfl⟩

open Vive.Core.Foreign (HeaderRead)
open Vive.Surface.Frame.Logical (readKind? headerRead)

def ReadName (kind : HeaderRead) (s : Cursor) (n : String) (t : Cursor) :=
  let ptr := if (kind = .size ∨ kind = .alignment) then advance s else s
  ((kind = .size ∨ kind = .alignment) → (token s).text = "(" ∧ (token (advance ptr)).text = ")") ∧
    Name (token ptr).text false ∧ kind.mark ++ (token ptr).text = n ∧
      (if (kind = .size ∨ kind = .alignment) then advance (advance ptr) else advance ptr) = t

theorem readName_iff : Reads (headerRead kind) s name t ↔ ReadName kind s name t := by
  by_cases sz : (kind = .size ∨ kind = .alignment) <;>
    simp [ReadName,headerRead,reads_ite,←Grammar.Lexical.name_iff,sz,and_assoc,exists_and_left]
  simp only [and_comm,and_left_comm,and_assoc,implies_true]

def Target (s : Cursor) (out : List String × Array Token) (t : Cursor) :=
  let address := decide ((token s).text = "*")
  let head := if address then advance s else s
  let arg := advance head
  let kind := readKind? (token head).text (token arg).text (token arg 1).text
  ∃ name next, (if address then Capture head name next else match kind with
    | none => Name (token head).text false ∧ (token head).text = name ∧ arg = next
    | some op => (token head).lexical ∧ ReadName op arg name next) ∧ ∃ abi v, ABI address next abi v ∧
    ∃ cb u, Callback v cb u ∧ ∃ mark, Effect u mark t ∧
      ([name] ++ cb.1 ++ mark ++ abi,cb.2) = out

theorem target_iff : Reads providerTarget s words t ↔ Target s words t := by
  by_cases addr : (token s).text = "*" <;>
    simp [providerTarget,Target,addr,accept_bind,reads_ite,capture_iff,←Grammar.Lexical.name_iff,
      abi_iff,callback_iff,effect_iff,and_assoc,exists_and_left]
  split <;> simp_all [seqRight_eq_bind,readName_iff,abi_iff,callback_iff,effect_iff,reads_ite,and_assoc,exists_and_left]

open Vive.Surface.Frame.Logical (assignment?)

def Assignment (ts : Array Token) (i : Nat) :=
  i < ts.size ∧ ts[i]!.text = "=" ∧ ∀ j, i < j → j < ts.size → ts[j]!.text ≠ "="

theorem assignment_iff : assignment? ts = some i ↔ Assignment ts i := by
  unfold assignment? Assignment
  generalize ts.size = n
  induction n with
  | zero => simp [assignment?.last]
  | succ n ih =>
    by_cases last : ts[n]!.text = "="
    · simp only [assignment?.last,last,beq_self_eq_true,↓reduceIte,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨by omega,last,by omega⟩
      · rintro ⟨bound,_,no⟩
        by_cases eq : n = i
        · exact eq
        · exact (no n (by omega) (by omega) last).elim
    · simp only [assignment?.last,beq_iff_eq,last,↓reduceIte,ih]
      constructor
      · rintro ⟨bound,here,no⟩
        refine ⟨by omega,here,fun j after end_ => ?_⟩
        by_cases eq : j = n
        · simpa [eq] using last
        · exact no j after (by omega)
      · rintro ⟨bound,here,no⟩
        have ne : i ≠ n := fun eq => last (eq ▸ here)
        exact ⟨by omega,here,fun j after end_ => no j after (by omega)⟩

end ViveProofs.Parser.Headers.External
