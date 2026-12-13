-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Groups
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Parser.Declarations.Module
import Std.Data.HashMap.Lemmas

/-! Named type declarations extend a lexical scope. A descendant can
    replace an inherited binding once. A broad type sets the fallback. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token lexFrame)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter remember addDefaults shadow declarationGroups namedDefaults signatureDefaults placeDefaults placeTypes)
open Operands (Operand operand_iff)
open Declarations (except_bind_ok)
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

private theorem modified : Reads (modify declarationGroups) s u t ↔ declarationGroups s = t := by
  cases u
  exact reads_modify _

def AddedDefaults (d : PlaceTypes) (edit : Bool) (s : Cursor) (out : PlaceTypes) (t : Cursor) :=
  ∃ xs table, Groups ["<eof>"] .roles {} (declarationGroups s) xs t ∧
    Extension (shadow d xs).named xs table ∧ addDefaults (shadow d xs) xs table edit = out

theorem named_defaults_iff : Reads (namedDefaults d .roles edit) s out t ↔ AddedDefaults d edit s out t := by
  simp [namedDefaults,AddedDefaults,modified,parameters_iff,extension_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨xs,_,groups,table,add,rfl,eq⟩; exact ⟨xs,groups,table,add,eq⟩
  · rintro ⟨xs,groups,table,add,eq⟩; exact ⟨xs,t,groups,table,add,rfl,eq⟩

def SignatureDefaults (d : PlaceTypes) (s : Cursor) (out : PlaceTypes) (t : Cursor) :=
  let edit := (token (advance s)).text == "edit"
  let sep := if edit then advance (advance s) else advance s
  (token s).text = "signature" ∧ (token sep).text = ":" ∧ AddedDefaults d edit (advance sep) out t

theorem signature_defaults_iff : Reads (signatureDefaults d) s out t ↔ SignatureDefaults d s out t := by
  by_cases ed : (token (advance s)).text = "edit" <;>
    simp [signatureDefaults,SignatureDefaults,accept_bind,ed,named_defaults_iff,and_assoc,exists_and_left]
  intro _ colon
  simp [colon]

inductive Places (known : PlaceTypes) (s : Cursor) : PlaceTypes → Cursor → Prop
  | fallback (kw : (token s).text = "places") (colon : (token (advance s)).text = ":")
      (fresh : known.defaultHere = false) (ty : TypeWord ["<eof>"] (advance (advance s)) type_ t) :
      Places known s {known with defaultType := some type_,defaultHere := true} t
  | named (kw : (token s).text = "places") (no : (token (advance s)).text ≠ ":")
      (fields : Groups ["<eof>"] .places {} (declarationGroups (advance s)) xs t)
      (add : Extension (shadow known xs).named xs table) :
      Places known s (Vive.Surface.Frame.Logical.addPlaces (shadow known xs) xs table) t

theorem places_iff : Reads (placeDefaults known) s vals t ↔ Places known s vals t := by
  simp [placeDefaults,namedDefaults,addDefaults,reads_ite,modified,accept_bind,typeWord_iff,parameters_iff,extension_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,(⟨no,_,_,fields,_,add,rfl,rfl⟩ | ⟨colon,fresh,_,ty,rfl⟩)⟩
    · exact .named kw no fields add
    · exact .fallback kw colon fresh ty
  · intro h
    cases h with
    | fallback kw colon fresh ty => exact ⟨kw,.inr ⟨colon,fresh,_,ty,rfl⟩⟩
    | named kw no fields add => exact ⟨kw,.inl ⟨no,_,_,fields,_,add,rfl,rfl⟩⟩

def Scanned (path : String) (line : Nat) (text : String) (ts : Array Token) :=
  Grammar.Lexer.Scan true path (.atPosition line 1) text.toList (.ok ts.toList)

def Defaults (path : String) (line : Nat) (text : String) (known result : PlaceTypes) :=
  ∃ ts t, Scanned path line text ts ∧ Places known {path,tokens := ts} result t

theorem defaults_iff : placeTypes path line text known = .ok result ↔ Defaults path line text known result := by
  simp only [placeTypes,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff,Prod.exists,finish_iff,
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
  | named _ _ _ add => exact add.earlier ((shadow_keeps _ _ (fun _ _ _ => local_)).trans prior)

end ViveProofs.Parser.Headers
