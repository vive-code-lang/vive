-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Parameters
import ViveProofs.Grammar.Identifier
import ViveProofs.Parser.Operands.Reader
import ViveProofs.Parser.Declarations.Collect
import ViveProofs.Parser.Declarations.Domain

/-! A group shares one mode and optional type annotation. An explicit
    annotation overrides the named and ambient type defaults for each
    field. The physical name grammar permits an internal hyphen. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter HeaderPart inputMode inheritedOpening symbol parameterMode parameterNames typeWord annotation parameter openingFields)
open Operands (Operand operand_iff)
open Declarations (Series manyWhile_iff)
open Grammar.Lexical (Name name_iff)

def Symbol (s : Cursor) (n : String) (t : Cursor) := (token s).text = n ∧ Name n true ∧ advance s = t

theorem symbol_iff : Reads symbol s n t ↔ Symbol s n t := by
  simp [symbol,Vive.Surface.Frame.Logical.placeToken,reads_ite,Symbol,name_iff,and_assoc,exists_and_left]
  by_cases eq : (token s).text = n <;> simp [eq]

theorem Symbol.span (h : Symbol s n t) : Span s t := by rw [←h.2.2]; exact .advance

def hasMode (s : Cursor) := (Name (token s 1).text false ∨ (token s 1).text = "..") ∧ (token s).text ∈ ["edit","take","val"]

def mode (part : HeaderPart) (s : Cursor) (m : String) (t : Cursor) : Prop :=
  match part with
  | .places | .roles => m = "" ∧ t = s
  | .results _ | .suffix _ => m = "" ∧ t = if (token s).text = "?" then advance s else s
  | .inputs =>
    if (token s).text = "?" then m = "out" ∧ t = advance s
    else (hasMode s ∧ m = (token s).text ∧ t = advance s) ∨ (¬hasMode s ∧ m = "" ∧ t = s)

theorem mode_iff : Reads (parameterMode part) s m t ↔ mode part s m t := by
  cases part with
  | places | roles => simp [parameterMode,mode,eq_comm]
  | results | suffix =>
    by_cases q : (token s).text = "?" <;> simp [parameterMode,mode,accept_bind,q,eq_comm,and_comm]
  | inputs =>
    by_cases q : (token s).text = "?" <;>
      simp [parameterMode,mode,accept_bind,reads_ite,q,name_iff,hasMode,and_assoc,exists_and_left]
    all_goals simp only [eq_comm,and_comm,and_assoc,and_left_comm]

theorem mode.span (h : mode part s m t) : Span s t := by
  cases part with
  | places | roles => rw [h.2]; exact .refl
  | results | suffix =>
    rw [h.2]
    split
    · exact .advance
    · exact .refl
  | inputs =>
    simp only [mode] at h
    split at h
    · rw [h.2]; exact .advance
    · rcases h with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
      · exact .advance
      · exact .refl

def further (stop : List String) (s : Cursor) := (token s).text ∉ ":" :: "," :: stop

inductive Names (stop : List String) (s : Cursor) : List String → Cursor → Prop
  | group (name : Symbol s x u) (others : Series (further stop) Symbol u xs t) : Names stop s (x :: xs) t

theorem names_iff : Reads (parameterNames stop) s xs t ↔ Names stop s xs t := by
  have no (xs : List String) (x : String) : xs.contains x = false ↔ x ∉ xs := by simp
  simp only [parameterNames,Vive.Surface.Frame.Logical.parameterNamesWith,reads_bind,symbol_iff,
    manyWhile_iff symbol_iff,reads_pure,Bool.not_eq_true',no]
  constructor
  · rintro ⟨_,_,n,_,_,rest,rfl,rfl⟩
    exact .group n rest
  · rintro ⟨n,rest⟩
    rename_i tail
    exact ⟨_,_,n,tail.toArray,_,rest,rfl,rfl⟩

theorem Names.span (h : Names stop s xs t) : Span s t := by
  cases h with | group n others => exact n.span.trans (others.span (fun x => x.span))

def TypeWord (stop : List String) (s : Cursor) (ty : String) (t : Cursor) :=
  ∃ raw, Operand stop s raw t ∧ Vive.Surface.Frame.TypeNames.expandNotation raw = ty

theorem typeWord_iff : Reads (typeWord stop) s ty t ↔ TypeWord stop s ty t := by
  simp [typeWord,TypeWord,operand_iff]

theorem TypeWord.span (h : TypeWord stop s ty t) : Span s t :=
  let ⟨_,read,_⟩ := h; read.span

inductive Annotation (stop : List String) (s : Cursor) : Option String → Cursor → Prop
  | inferred (no : (token s).text ≠ ":") : Annotation stop s none s
  | given (op : (token s).text = ":") (read : TypeWord ("," :: stop) (advance s) ty t) : Annotation stop s (some ty) t

theorem annotation_iff : Reads (annotation stop) s ty t ↔ Annotation stop s ty t := by
  simp [annotation,accept_bind,typeWord_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨kw,_,read,rfl⟩)
    · exact .inferred no
    · exact .given kw read
  · intro h
    cases h with
    | inferred no => exact .inl ⟨no,rfl,rfl⟩
    | given kw read => exact .inr ⟨kw,_,read,rfl⟩

theorem Annotation.span (h : Annotation stop s ty t) : Span s t := by
  cases h with
  | inferred => exact .refl
  | given _ read => exact Span.advance.trans read.span

def lookup (part : HeaderPart) (defaults : PlaceTypes) (supplied : Option String) (n : String) :=
  supplied <|> part.declaredType? n <|> (defaults.named[n]? <|> defaults.defaultType)

inductive Typed (part : HeaderPart) (defaults : PlaceTypes) (m : String) (supplied : Option String) : List String → List Parameter → Prop
  | nil : Typed part defaults m supplied [] []
  | field (found : lookup part defaults supplied n = some ty) (rest : Typed part defaults m supplied ns xs) :
      Typed part defaults m supplied (n :: ns) (⟨[],n,ty,inputMode part defaults m supplied n,inheritedOpening part defaults m supplied n,none,false⟩ :: xs)

theorem parameter_iff : Reads (parameter part defaults m ann n) s p t ↔
    ∃ ty, lookup part defaults ann n = some ty ∧ p = ⟨[],n,ty,inputMode part defaults m ann n,inheritedOpening part defaults m ann n,none,false⟩ ∧ s = t := by
  unfold parameter lookup PlaceTypes.lookup
  cases ann <|> part.declaredType? n <|> (defaults.named[n]? <|> defaults.defaultType) <;> simp [eq_comm]

theorem typed_iff {ns : List String} : Reads (ns.mapM (parameter part defaults m ann)) s ps t ↔ Typed part defaults m ann ns ps ∧ s = t := by
  induction ns generalizing s ps with
  | nil => simp; intro _; exact ⟨fun e => by cases e; exact .nil, fun h => by cases h; rfl⟩
  | cons x xs ih =>
    simp [List.mapM_cons,parameter_iff,ih,and_assoc,exists_and_left]
    constructor
    · rintro ⟨_,_,⟨_,known,rfl,rfl⟩,_,tail,rfl,rfl⟩
      exact ⟨.field known tail,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h with | field known tail => exact ⟨_,_,⟨_,known,rfl,rfl⟩,_,tail,rfl,rfl⟩

theorem Typed.names (h : Typed part defaults m ann ns ps) : ps.map Parameter.name = ns := by
  induction h <;> simp_all

theorem Typed.fields (h : Typed part defaults m ann ns ps) (x : Parameter) (mem : x ∈ ps) :
    x.mode = inputMode part defaults m ann x.name ∧ lookup part defaults ann x.name = some x.ty := by
  induction h with
  | nil => simp at mem
  | field ty _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨rfl,ty⟩
    · exact ih rest

def OpeningFields (s : Cursor) (fs : List String) (t : Cursor) :=
  ((token s).text = ".." ∧ [] = fs ∧ advance s = t) ∨
  ((token s).text ≠ ".." ∧ Names [")"] s fs t)

theorem openingFields_iff : Reads openingFields s fs t ↔ OpeningFields s fs t := by
  simp [openingFields,OpeningFields,accept_bind,names_iff,and_assoc,exists_and_left]
  simp only [or_comm,and_comm,and_left_comm]

theorem OpeningFields.span (h : OpeningFields s fs t) : Span s t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,ns⟩
  · exact Span.advance
  · exact ns.span

end ViveProofs.Parser.Headers
