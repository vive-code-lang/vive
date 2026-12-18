-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Groups
import ViveProofs.Parser.Lists
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Except
import Std.Data.HashMap.Lemmas

/-! Named type declarations extend a lexical scope. A descendant can
    replace an inherited binding once. A broad type sets the fallback. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token lex)
open Vive.Surface.Frame
open Vive.Surface.Frame.Logical (Parameter remember addDefaults shadow declarationGroups roleCursor namedDefaults signatureDefaults placeDefaults placeTypes)
open Operands (Operand operand_iff)
open Std (HashMap)

abbrev Table := HashMap String String

inductive Extension : Table → List Parameter → Table → Prop
  | done : Extension a [] a
  | added (fresh : a[x.name]? = none) (tail : Extension (a.insert x.name x.ty) xs b) : Extension a (x :: xs) b

theorem extension_iff {xs : List Parameter} : Reads (xs.foldlM remember a) s b t ↔ Extension a xs b ∧ s = t := by
  induction xs generalizing a s with
  | nil => simp; intro _; exact ⟨fun e => by cases e; exact .done,fun h => by cases h; rfl⟩
  | cons x xs ih =>
    simp [List.foldlM_cons,remember,reads_ite,ih,and_assoc,exists_and_left,HashMap.contains_eq_isSome_getElem?]
    constructor
    · rintro ⟨no,tail,e⟩; exact ⟨.added (by simpa using no) tail,e⟩
    · rintro ⟨h,e⟩; cases h with | added no tail => exact ⟨by simpa using no,tail,e⟩

theorem Extension.earlier {n : String} (h : Extension a xs b) (known : a[n]? = some ty) : b[n]? = some ty := by
  induction h with
  | done => exact known
  | @added a xs b x fresh _ ih =>
    have neq : x.name ≠ n := by intro e; rw [e,known] at fresh; cases fresh
    apply ih
    simpa [HashMap.getElem?_insert,neq] using known

theorem Extension.member (h : Extension a xs b) (mem : x ∈ xs) : b[x.name]? = some x.ty := by
  induction h with
  | done => simp at mem
  | added fresh tail ih =>
    rcases List.mem_cons.mp mem with rfl | found
    · exact tail.earlier (by simp)
    · exact ih found

theorem Extension.fresh (h : Extension a xs b) (mem : x ∈ xs) : a[x.name]? = none := by
  induction h with
  | done => simp at mem
  | @added a xs b y new_ tail ih =>
    rcases List.mem_cons.mp mem with rfl | found
    · exact new_
    have no := ih found
    by_cases eq : y.name = x.name
    · simpa [eq] using new_
    · simpa [HashMap.getElem?_insert,eq] using no

theorem Extension.distinct (h : Extension a xs b) : (xs.map Parameter.name).Nodup := by
  induction h with
  | done => simp
  | added fresh tail ih =>
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro mem
    obtain ⟨x,mem,eq⟩ := List.mem_map.mp mem
    have no := tail.fresh mem
    rw [eq] at no
    simp at no

def AddedDefaults (d : PlaceTypes) (edit : Bool) (s : Cursor) (out : PlaceTypes) (t : Cursor) :=
  ∃ xs table, Groups ["<eof>"] .roles {} (declarationGroups s) xs t ∧
    Extension (shadow d xs).named xs table ∧
      addDefaults (shadow d xs) xs table edit = out

theorem named_defaults_iff : Reads (namedDefaults d .roles edit) s out t ↔ AddedDefaults d edit s out t := by
  simp [namedDefaults,AddedDefaults,parameters_iff,extension_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨xs,_,groups,table,add,rfl,eq⟩; exact ⟨xs,groups,table,add,eq⟩
  · rintro ⟨xs,groups,table,add,eq⟩; exact ⟨xs,t,groups,table,add,rfl,eq⟩

/-- A public label carries the original site and the lexical name used
    by procedure signatures, including protected words. -/
def Label (s : Cursor) (v : Token) (t : Cursor) :=
  (token s).operandName.unquoted = v ∧ Symbol s v.text t

theorem label_iff : Reads Logical.placeToken s v t ↔ Label s v t := by
  by_cases eq : (token s).operandName.unquoted = v <;>
    simp [Logical.placeToken,bindingName,Vive.Surface.booleanWord,reads_ite,Label,Symbol,
      Grammar.Lexical.name_iff,eq,and_assoc,exists_and_left]

theorem Label.span (h : Label s v t) : Span s t := h.2.span

private theorem labels_iff : Reads (Vive.Surface.Parser.commaList Logical.placeToken) s xs t ↔
    Separated Label s xs.toList t := by
  rw [commaList_iff]
  exact ⟨fun h => h.map (fun _ _ _ => label_iff.mp),fun h => h.map (fun _ _ _ => label_iff.mpr)⟩

inductive TypeParameters (s : Cursor) : List Token → Cursor → Prop
  | absent (no : (token s).text ≠ "<") : TypeParameters s [] s
  | names (op : (token s).text = "<") (params : Separated Label (advance s) xs u)
      (cl : (token u).text = ">") : TypeParameters s xs (advance u)

theorem typeParameters_iff : Reads Logical.typeParameters s vals t ↔ TypeParameters s vals t := by
  simp [Logical.typeParameters,accept_bind,labels_iff,and_assoc,exists_and_left]
  constructor
  · rintro (⟨no,rfl,rfl⟩ | ⟨op,_,_,params,cl,rfl,rfl⟩)
    · exact .absent no
    · exact .names op params cl
  · intro h
    cases h with
    | absent no => exact .inl ⟨no,rfl,rfl⟩
    | @names xs u op params cl => exact .inr ⟨op,vals.toArray,u,params,cl,rfl,rfl⟩

theorem TypeParameters.span (h : TypeParameters s ns t) : Span s t := by
  cases h with
  | absent => exact .refl
  | names _ params => exact (Span.advance.trans (params.span (fun n => n.span))).trans .advance

def RoleParameters (s t : Cursor) :=
  ∃ params u, TypeParameters s params u ∧
    (params.isEmpty ∨ ∃ x, Vive.Core.declaredName ("roles<" ++ ",".intercalate (params.map (·.text)) ++ ">") = .ok x) ∧
    roleCursor params u = t

theorem roleParameters_iff : Reads Logical.roleParameters s v t ↔ v = () ∧ RoleParameters s t := by
  cases v
  simp only [true_and]
  simp only [Logical.roleParameters,reads_bind,typeParameters_iff,RoleParameters]
  refine exists_congr fun params => exists_congr fun u => and_congr_right fun _ => ?_
  cases empty : params.isEmpty <;>
    cases result : Vive.Core.declaredName ("roles<" ++ ",".intercalate (params.map (·.text)) ++ ">") <;>
    simp [empty,result]

def SignatureDefaults (d : PlaceTypes) (s : Cursor) (out : PlaceTypes) (t : Cursor) :=
  (token s).text = "signature" ∧ ∃ u, RoleParameters (advance s) u ∧
    ((token u).text ≠ "edit" ∧ (token u).text = ":" ∧ (token u).lexical ∧ AddedDefaults d false (advance u) out t ∨
     (token u).text = "edit" ∧ (token u).lexical ∧ (token (advance u)).text = ":" ∧ (token (advance u)).lexical ∧ AddedDefaults d true (advance (advance u)) out t)

theorem signature_defaults_iff : Reads (signatureDefaults d) s out t ↔ SignatureDefaults d s out t := by
  simp [signatureDefaults,SignatureDefaults,accept_bind,roleParameters_iff,named_defaults_iff,and_assoc,exists_and_left]

inductive Places (known : PlaceTypes) (s : Cursor) : PlaceTypes → Cursor → Prop
  | fallback (kw : (token s).text = "places") (roles : RoleParameters (advance s) u)
      (colon : (token u).text = ":" ∧ (token u).lexical) (fresh : known.defaultHere = false)
      (ty : TypeWord ["<eof>"] (advance u) type_ t) :
      Places known s {known with defaultType := some type_,defaultHere := true} t
  | named (kw : (token s).text = "places") (roles : RoleParameters (advance s) u)
      (no : (token u).text ≠ ":")
      (fields : Groups ["<eof>"] .places {} (declarationGroups u) xs t)
      (add : Extension (shadow known xs).named xs table) :
      Places known s (Logical.addPlaces (shadow known xs) xs table) t

theorem places_iff : Reads (placeDefaults known) s vals t ↔ Places known s vals t := by
  simp [placeDefaults,roleParameters_iff,namedDefaults,addDefaults,reads_ite,accept_bind,typeWord_iff,parameters_iff,extension_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,u,roles,(⟨no,_,_,fields,_,add,rfl,rfl⟩ | ⟨colon,written,fresh,_,ty,rfl⟩)⟩
    · exact .named kw roles no fields add
    · exact .fallback kw roles ⟨colon,written⟩ fresh ty
  · intro h
    cases h with
    | fallback kw roles colon fresh ty => exact ⟨kw,_,roles,.inr ⟨colon.1,colon.2,fresh,_,ty,rfl⟩⟩
    | named kw roles no fields add => exact ⟨kw,_,roles,.inl ⟨no,_,_,fields,_,add,rfl,rfl⟩⟩

def Scanned (path : String) (line : Nat) (text : String) (ts : Array Token) :=
  Grammar.Lexer.Scan path (.atPosition line 1) text.toList (.ok ts.toList)

def Defaults (path : String) (line : Nat) (text : String) (known result : PlaceTypes) :=
  ∃ ts t, Scanned path line text ts ∧ Places known {path,tokens := ts} result t

theorem defaults_iff : placeTypes path line text known = .ok result ↔ Defaults path line text known result := by
  simp only [placeTypes,except_bind_ok_iff,Grammar.Lexer.lex_ok_iff,Prod.exists,finish_iff,
    pure,Except.pure,Except.ok.injEq,places_iff,Defaults,Scanned,exists_and_right,exists_and_left,exists_eq_right]

theorem shadow_keeps {n : String} (known : PlaceTypes) (xs : List Parameter)
    (keep : ∀ x ∈ xs, x.name = n → known.inherited.contains n = false) :
    (shadow known xs).named[n]? = known.named[n]? := by
  unfold shadow
  split
  · rfl
  rename_i populated
  clear populated
  induction xs generalizing known with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons]
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp keep
    by_cases inherited : known.inherited.contains p.name
    · have ne : p.name ≠ n := by intro eq; rw [eq,head eq] at inherited; cases inherited
      simp only [inherited,Bool.not_true,Bool.false_eq_true,if_false]
      rw [ih _ (by simpa [HashMap.contains_erase,ne] using tail)]
      simp [HashMap.getElem?_erase,ne]
    · simp only [inherited,Bool.not_false,if_true]
      exact ih known tail

theorem Defaults.preserves {n : String} (h : Defaults path line text known result) (prior : known.named[n]? = some ty)
    (local_ : known.inherited.contains n = false) :
    result.named[n]? = some ty := by
  obtain ⟨_,_,_,r⟩ := h
  cases r with
  | fallback => exact prior
  | named _ _ _ _ add => exact add.earlier ((shadow_keeps _ _ (fun _ _ _ => local_)).trans prior)

end ViveProofs.Parser.Headers
