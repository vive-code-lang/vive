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
open Vive.Surface.Frame.Logical (Parameter HeaderPart inputMode symbol parameterMode parameterNames typeWord annotation parameter openingFields openingTarget openingBefore? InputOpening openedParameter parameterGroup readDefault resultInitializer)
open Operands (Operand operand_iff)
open Declarations (Series manyWhile_iff)
open Grammar.Lexical (Name name_iff)

def Symbol (s : Cursor) (n : String) (t : Cursor) := (token s).text = n ∧ Name n true ∧ advance s = t

theorem symbol_iff : Reads symbol s n t ↔ Symbol s n t := by
  simp [symbol,reads_ite,Symbol,name_iff,and_assoc,exists_and_left]
  by_cases eq : (token s).text = n <;> simp [eq]

theorem Symbol.span (h : Symbol s n t) : Span s t := by rw [←h.2.2]; exact .advance

def hasMode (s : Cursor) := (Name (token s 1).text false ∨ (token s 1).text = "..") ∧ (token s).text ∈ ["edit","take","val"]

def mode (part : HeaderPart) (s : Cursor) (m : String) (t : Cursor) : Prop :=
  match part with
  | .places => m = "" ∧ t = s
  | .results | .suffix => m = "" ∧ t = if (token s).text = "?" then advance s else s
  | .inputs =>
    if (token s).text = "?" then m = "out" ∧ t = advance s
    else (hasMode s ∧ m = (token s).text ∧ t = advance s) ∨ (¬hasMode s ∧ m = "" ∧ t = s)

theorem mode_iff : Reads (parameterMode part) s m t ↔ mode part s m t := by
  cases part with
  | places => simp [parameterMode,mode,eq_comm]
  | results | suffix =>
    by_cases q : (token s).text = "?" <;> simp [parameterMode,mode,accept_bind,q,eq_comm,and_comm]
  | inputs =>
    by_cases q : (token s).text = "?" <;>
      simp [parameterMode,mode,accept_bind,reads_ite,q,name_iff,hasMode,and_assoc,exists_and_left]
    all_goals simp only [eq_comm,and_comm,and_assoc,and_left_comm]

theorem mode.span (h : mode part s m t) : Span s t := by
  cases part with
  | places => rw [h.2]; exact .refl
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
  simp only [parameterNames,reads_bind,symbol_iff,manyWhile_iff symbol_iff,reads_pure,Bool.not_eq_true',no]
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

def lookup (defaults : PlaceTypes) (supplied : Option String) (n : String) := supplied <|> (defaults.named[n]? <|> defaults.defaultType)

inductive Typed (part : HeaderPart) (defaults : PlaceTypes) (m : String) (supplied : Option String) : List String → List Parameter → Prop
  | nil : Typed part defaults m supplied [] []
  | field (found : lookup defaults supplied n = some ty) (rest : Typed part defaults m supplied ns xs) :
      Typed part defaults m supplied (n :: ns) (⟨n,ty,inputMode part defaults m supplied n,none,none⟩ :: xs)

private theorem parameter_iff : Reads (parameter part defaults m ann n) s p t ↔
    ∃ ty, lookup defaults ann n = some ty ∧ p = ⟨n,ty,inputMode part defaults m ann n,none,none⟩ ∧ s = t := by
  unfold parameter lookup PlaceTypes.lookup
  cases ann <|> (defaults.named[n]? <|> defaults.defaultType) <;> simp [eq_comm]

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
    x.mode = inputMode part defaults m ann x.name ∧ lookup defaults ann x.name = some x.ty := by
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

def Target (s : Cursor) (target : String × List String) (t : Cursor) :=
  ((token s).text = ".." ∧ ∃ n, Symbol (advance s) n t ∧ (n,[]) = target) ∨
  ((token s).text ≠ ".." ∧ ∃ n u, Symbol s n u ∧ (token u).text = "(" ∧
    ∃ fs v, OpeningFields (advance u) fs v ∧ (token v).text = ")" ∧ (n,fs) = target ∧ advance v = t)

theorem target_iff : Reads openingTarget s target t ↔ Target s target t := by
  simp [openingTarget,Target,accept_bind,symbol_iff,openingFields_iff,and_assoc,exists_and_left]
  simp only [or_comm,and_comm,and_left_comm]

theorem Target.valid (h : Target s target t) : Name target.1 true := by
  rcases h with ⟨_,_,n,rfl⟩ | ⟨_,_,_,n,_,_,_,_,_,rfl,_⟩ <;> exact n.2.1

theorem Target.span (h : Target s target t) : Span s t := by
  rcases h with ⟨_,_,n,_⟩ | ⟨_,_,_,n,_,_,_,fields,_,_,rfl⟩
  · exact Span.advance.trans n.span
  · exact n.span.trans (Span.advance.trans (fields.span.trans Span.advance))

private theorem openingBefore_eq (sep : String) (s : Cursor) :
    openingBefore? sep s =
      if (token s).text = ".." ∨ (token s 1).text = "(" then
        match openingTarget s with
        | .ok (name, fields) t =>
          if t.tokens[t.pos]?.any (·.text == sep) then
            .ok (some ((token s).toSite.token name, (InputOpening.mk (token s).toSite fields).bindings name)) t
          else .ok none s
        | .error .. => .ok none s
      else .ok none s := by
  unfold openingBefore?
  simp only [bind,EStateM.bind,peek_eq,peekAt_eq]
  by_cases h : (token s).text = ".." <;> by_cases h' : (token s 1).text = "(" <;> simp [h,h'] <;> try rfl
  all_goals simp only [pure,EStateM.pure,get,getThe,MonadStateOf.get,EStateM.get,set,EStateM.bind]
  all_goals cases hit : openingTarget s with
    | error _ _ => rfl
    | ok args q => cases args; simp only; split <;> rfl

theorem openingBefore_iff : Reads (openingBefore? sep) s (some out) t ↔
    ((token s).text = ".." ∨ (token s 1).text = "(") ∧
    ∃ target, Target s target t ∧ t.tokens[t.pos]?.any (·.text == sep) ∧
      ((token s).toSite.token target.1, (InputOpening.mk (token s).toSite target.2).bindings target.1) = out := by
  simp only [← target_iff,Reads,openingBefore_eq]
  by_cases h : (token s).text = ".." ∨ (token s 1).text = "("
  · simp only [h,if_true,true_and]
    cases hit : openingTarget s with
    | error _ _ => simp
    | ok pair q =>
      cases pair
      by_cases eq : q = t
      · subst q; by_cases ok : t.tokens[t.pos]?.any (·.text == sep) <;> simp [ok]
      · by_cases ok : q.tokens[q.pos]?.any (·.text == sep) <;> simp [eq,ok]
  · simp [h]

theorem openingBefore_absent (h : Reads (openingBefore? sep) s none t) : t = s := by
  rw [Reads,openingBefore_eq] at h
  split at h
  · split at h
    · split at h <;> cases h; rfl
    · cases h; rfl
  · cases h; rfl

def Opened (stop : List String) (m : String) (defaults : PlaceTypes) (s : Cursor) (p : Parameter) (t : Cursor) :=
  m ≠ "out" ∧ ∃ target v, Target s target v ∧ ∃ ann, Annotation stop v ann t ∧
    ∃ ty, lookup {defaults with defaultType := none} ann target.1 = some ty ∧
      ⟨target.1,ty,inputMode .inputs {defaults with defaultType := none} m ann target.1,some ⟨(token s).toSite,target.2⟩,none⟩ = p

theorem opened_iff : Reads (openedParameter stop m defaults) s p t ↔ Opened stop m defaults s p t := by
  simp [openedParameter,Opened,reads_ite,target_iff,parameter_iff,annotation_iff,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨a,b,u,target,ann,_,read,_,⟨ty,known,rfl,rfl⟩,found⟩
    exact ⟨a,b,u,target,ann,read,ty,known,found⟩
  · rintro ⟨a,b,v,target,ann,read,ty,known,found⟩
    exact ⟨a,b,v,target,ann,t,read,_,⟨ty,known,rfl,rfl⟩,found⟩

def Defaulted (part : HeaderPart) (xs : List Parameter) (s : Cursor) (ys : List Parameter) (t : Cursor) :=
  let written := (part = .inputs ∨ part = .suffix ∧ resultInitializer s) ∧ (token s).text = "="
  (¬written ∧ xs = ys ∧ s = t) ∨
    (written ∧ ∃ v, Declarations.Signed (advance s) v t ∧
      (∀ p ∈ xs, p.acceptsDefault) ∧ (xs.map fun p => {p with defaultValue? := some v}) = ys)

theorem default_iff : Reads (readDefault part xs) s ys t ↔ Defaulted part xs s ys t := by
  by_cases mark : (token s).text = "=" <;> by_cases init : resultInitializer s <;> cases part <;>
    simp [readDefault,Defaulted,init,accept_bind,Declarations.signed_iff,reads_ite,mark,and_assoc,exists_and_left]
  all_goals simp [exists_eq_left,exists_eq_right,and_left_comm,and_comm,and_assoc]

theorem Defaulted.span (h : Defaulted part xs s ys t) : Span s t := by
  rcases h with ⟨_,_,rfl⟩ | ⟨_,_,v,_,_⟩
  · exact .refl
  · exact Span.advance.trans v.span

def Group (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (s : Cursor) (ps : List Parameter) (t : Cursor) :=
  ∃ m u, mode part s m u ∧
    let marked := part = .inputs ∧ ((token u).text = ".." ∨ (token u 1).text = "(")
    (marked ∧ ∃ p, Opened stop m defaults u p t ∧ [p] = ps) ∨
    (¬marked ∧
      let ends := if part matches .inputs then "=" :: stop else stop
      ∃ names v, Names ends u names v ∧ ∃ ty w xs, Annotation ends v ty w ∧
        Typed part defaults m ty names xs ∧ Defaulted part xs w ps t)

theorem group_iff : Reads (parameterGroup stop part defaults) s ps t ↔ Group stop part defaults s ps t := by
  cases part <;> simp [parameterGroup,Group,default_iff,mode_iff,opened_iff,names_iff,annotation_iff,typed_iff,reads_ite,and_assoc,exists_and_left]

theorem Group.span (h : Group stop part defaults s ps t) : Span s t := by
  obtain ⟨_,_,m,⟨_,group⟩ | ⟨_,group⟩⟩ := h
  · obtain ⟨_,⟨_,_,_,n,_,ty,_⟩,_⟩ := group
    exact m.span.trans (n.span.trans ty.span)
  · obtain ⟨_,_,ns,_,_,_,ty,_,d⟩ := group
    exact ((m.span.trans ns.span).trans ty.span).trans d.span

end ViveProofs.Parser.Headers
