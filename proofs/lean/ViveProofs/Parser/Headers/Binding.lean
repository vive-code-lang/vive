-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Provider
import ViveProofs.Parser.Headers.Arithmetic
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Declarations.Lists

/-! The first outer equals sign introduces a symbol or an address. An optional C
    signature precedes the callback and effect clauses. -/
namespace ViveProofs.Parser.Headers.External
open Vive.Surface (Token Cursor)
open Vive.Surface.Frame.Logical (cPointer cCell cInput functionHint cABI callback effect providerTarget cBinding?)
open Operands (Operand)
open Grammar.Lexical (Name)

def Pointer (s : Cursor) (kind word : String) (t : Cursor) :=
  Vive.Core.Foreign.isCBase (token s).text ∧ (token (advance s)).text = "*" ∧
    advance (advance s) = t ∧ kind ++ (token s).text ++ ">" = word

def CPointer (s : Cursor) (word : String) (t : Cursor) :=
  if (token s).text = "const" then Pointer (advance s) "cptr<" word t
  else Pointer s "ptr<" word t

private theorem pointer_iff : Reads (cPointer (token s)) (advance s) word t ↔ CPointer s word t := by
  by_cases ro : (token s).text = "const" <;>
    simp [cPointer,reads_ite,CPointer,Pointer,ro,and_assoc,exists_and_left]

def Cell (s : Cursor) (word : String) (t : Cursor) :=
  ∃ ptr u, CPointer s ptr u ∧
    ((token u).text ≠ "*" ∧ (token s).text ≠ "const" ∧ (token s).text = word ∧ u = t ∨
     (token u).text = "*" ∧ ptr = word ∧ advance u = t)

private theorem cell_iff : Reads cCell s word t ↔ Cell s word t := by
  simp [cCell,Cell,accept_bind,reads_ite,pointer_iff,and_assoc,exists_and_left]

def Input (s : Cursor) (word : String) (t : Cursor) :=
  if (token s).text = "_" ∧ (token (advance s)).text ≠ "*" then "arg" = word ∧ advance s = t
  else if (token (advance s)).text ≠ ":" then CPointer s word t
  else if (token s).text = "out" ∨ (token s).text = "inout" then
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
    Declarations.Parens Input s args.toList t := by
  rw [Declarations.parens_iff]
  exact ⟨fun h => h.map (fun _ _ _ => input_iff.mp),fun h => h.map (fun _ _ _ => input_iff.mpr)⟩

def Hints (s : Cursor) (args : Array String) (t : Cursor) :=
  if (token s).text = "(" then Declarations.Parens Input s args.toList t else #[] = args ∧ s = t

def FunctionHint (mode : String) (s : Cursor) (hint : String) (t : Cursor) :=
  if mode = "nullable" ∨ mode = "nonnull" then
    (token s).text = "(" ∧ ∃ ptr u, CPointer (advance s) ptr u ∧
      (token u).text = ")" ∧ advance u = t ∧ "fn<" ++ ptr ++ ">" = hint
  else if mode = "value" ∧ (token s).text = "(" then
    Vive.Core.Foreign.isCBase (token (advance s)).text ∧ (token (advance (advance s))).text = ")" ∧
      advance (advance (advance s)) = t ∧ "fn<" ++ (token (advance s)).text ++ ">" = hint
  else "fn" = hint ∧ s = t

theorem function_iff : Reads (functionHint mode) s hint t ↔ FunctionHint mode s hint t := by
  by_cases ret : mode = "nullable" ∨ mode = "nonnull"
  · simp [functionHint,FunctionHint,ret,pointer_iff,and_assoc,exists_and_left]
  by_cases value : mode = "value" <;> by_cases scalar : (token s).text = "(" <;>
    simp [functionHint,FunctionHint,ret,value,scalar,reads_ite,accept_bind,and_assoc,exists_and_left]

def schema (mode : String) (inputs : List String) :=
  ["abi", mode ++ (if inputs.isEmpty then "" else "<" ++ String.intercalate "," inputs ++ ">")]

def ResultHint (mode : String) (inputs : List String) (s : Cursor) (words : List String) (t : Cursor) :=
  (mode = "end" ∧ (token s).text = "(" ∧ Name (token (advance s)).text false ∧
    (token (advance (advance s))).text = ")" ∧
    advance (advance (advance s)) = t ∧ schema mode ((token (advance s)).text :: inputs) = words) ∨
  (mode ≠ "end" ∧ schema mode inputs = words ∧ s = t)

def ABI (address : Bool) (s : Cursor) (words : List String) (t : Cursor) :=
  if !address ∧ (token s).text ∈ ["via","effect","nowait","<eof>"] then [] = words ∧ s = t
  else ∃ args u, Hints s args u ∧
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
    simp [Hints,hints,parens,function_iff,reads_ite,ResultHint,schema,←Grammar.Lexical.name_iff,and_assoc,exists_and_left]

def Capture (s : Cursor) (name : String) (t : Cursor) :=
  Name (token s).text false ∧ (token s).text = name ∧ advance s = t

private theorem capture_iff : Reads (do
    let input ← Vive.Surface.take
    unless Vive.Identifier.valid input.text do
      Vive.Surface.syntaxError input "expected a captured parameter name"
    return input.text) = Capture := by
  funext s name t
  apply propext
  simp [Capture,reads_ite,←Grammar.Lexical.name_iff,and_assoc]

inductive Callback (s : Cursor) : List String → Cursor → Prop
  | none_ (no : (token s).text ≠ "via") : Callback s [] s
  | named (kw : (token s).text = "via") (cb : Operand ["(","effect","nowait","<eof>"] (advance s) n t)
      (no : (token t).text ≠ "(") : Callback s ["via",n] t
  | bound (kw : (token s).text = "via") (cb : Operand ["(","effect","nowait","<eof>"] (advance s) n u)
      (args : Declarations.Parens Capture u names t) (some_ : names ≠ []) :
      Callback s ["via",n,"bind",String.intercalate "," names] t

theorem callback_iff : Reads callback s words t ↔ Callback s words t := by
  have captured := capture_iff
  simp at captured
  simp [callback,accept_bind,reads_ite,Operands.operand_iff,Declarations.parens_iff,captured,
    and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,_,cb,rest⟩)
    · exact .none_ no
    rcases rest with ⟨_,names,_,args,some_,rfl,rfl⟩ | ⟨no,rfl,rfl⟩
    · exact .bound kw cb args (by simpa using some_)
    · exact .named kw cb no
  · intro h
    cases h with
    | none_ no => exact .inl ⟨no,rfl,rfl⟩
    | named kw cb no => exact .inr ⟨kw,_,_,cb,.inr ⟨no,rfl,rfl⟩⟩
    | @bound name u names t kw cb args some_ =>
      have op : (token u).text = "(" := by cases args <;> assumption
      exact .inr ⟨kw,_,_,cb,.inl ⟨op,names.toArray,_,args,by simpa using some_,rfl,rfl⟩⟩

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

def Target (s : Cursor) (words : List String) (t : Cursor) :=
  let address := decide ((token s).text = "*")
  let head := if address then advance s else s
  let arg := advance head
  let kind := if address then none else readKind? (token head).text (token arg).text (token arg 1).text
  ∃ name next, (match kind with
    | none => Name (token head).text false ∧ (token head).text = name ∧ arg = next
    | some op => ReadName op arg name next) ∧ ∃ abi v, ABI address next abi v ∧
    ∃ cb u, Callback v cb u ∧ ∃ mark, Effect u mark t ∧
      ["c", name] ++ cb ++ mark ++ abi = words

theorem target_iff : Reads providerTarget s words t ↔ Target s words t := by
  by_cases addr : (token s).text = "*" <;>
    simp [providerTarget,Target,addr,accept_bind,reads_ite,←Grammar.Lexical.name_iff,
      abi_iff,callback_iff,effect_iff,and_assoc,exists_and_left]
  split <;> simp_all [readName_iff,abi_iff,callback_iff,effect_iff,reads_ite,and_assoc,exists_and_left]

open Vive.Surface.Frame.Logical (assignment? bodyMarker? bareInputs)
open Vive.Surface.Frame.Logical.Direct (bodyMarker firstMarker? nesting endInputs inputInitializer)

def Marker (ts : Array Token) (inputs : Bool) (i d : Nat) (word : String) :=
  d = 0 ∧ (word = "=>" ∨ word = "=" ∧ (inputs → ¬inputInitializer ts i))

private theorem marker_iff : (d == 0 && bodyMarker ts i word false inputs) ↔ Marker ts inputs i d word := by
  cases inputs <;> simp [bodyMarker,Marker]

inductive FirstMarker (ts : Array Token) : Bool → Nat → Nat → Nat → Prop
  | here (h : i < ts.size) (hit : Marker ts b i d ts[i].text) : FirstMarker ts b i d i
  | next (h : i < ts.size) (skip : ¬Marker ts b i d ts[i].text)
      (tail : FirstMarker ts (b && !(d == 0 && endInputs ts[i].text)) (i+1) (nesting d ts[i].text) j) :
      FirstMarker ts b i d j

private theorem found (h : firstMarker? ts false b i d = some j) : FirstMarker ts b i d j := by
  rw [firstMarker?] at h
  split at h
  · rename_i f
    dsimp only at h
    split at h
    · rename_i hit
      cases Option.some.inj h
      exact .here f (marker_iff.mp hit)
    · rename_i skip
      exact .next f (mt marker_iff.mpr skip) (found h)
  · cases h
termination_by ts.size - i

private theorem located (h : FirstMarker ts b i d j) : firstMarker? ts false b i d = some j := by
  induction h with
  | here f hit => rw [firstMarker?]; simp only [f,↓reduceDIte,marker_iff,hit,↓reduceIte]
  | next f skip _ ih => rw [firstMarker?]; simp only [f,↓reduceDIte,marker_iff,skip,↓reduceIte,ih]

def Assignment (ts : Array Token) (i : Nat) := FirstMarker ts (bareInputs ts) 0 0 i ∧ ts[i]!.text = "="

theorem assignment_iff : assignment? ts = some i ↔ Assignment ts i := by
  have first : bodyMarker? ts = some i ↔ FirstMarker ts (bareInputs ts) 0 0 i := ⟨found,located⟩
  simp [assignment?,Assignment,←first]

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
