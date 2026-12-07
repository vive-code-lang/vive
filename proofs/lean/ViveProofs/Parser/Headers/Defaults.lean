-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Headers.Groups
import ViveProofs.Grammar.Lexer.Scanning
import ViveProofs.Parser.Declarations.Module
import Std.Data.HashMap.Lemmas

/-! Named type declarations add fresh entries without shadowing any
    earlier binding. The ambient declaration changes only the fallback. -/
namespace ViveProofs.Parser.Headers
open Vive.Surface (Cursor Token lexFrame)
open Vive.Surface.Frame (PlaceTypes)
open Vive.Surface.Frame.Logical (Parameter remember addDefaults declarationGroups namedDefaults signatureDefaults placeDefaults placeTypes)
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
    Extension d.named xs table ∧ addDefaults d xs table edit = out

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
      (ty : TypeWord ["<eof>"] (advance (advance s)) type_ t) :
      Places known s {known with defaultType := some type_} t
  | named (kw : (token s).text = "places") (no : (token (advance s)).text ≠ ":")
      (fields : Groups ["<eof>"] .places {} (declarationGroups (advance s)) xs t) (add : Extension known.named xs table) :
      Places known s {known with named := table} t

theorem places_iff : Reads (placeDefaults known) s vals t ↔ Places known s vals t := by
  simp [placeDefaults,namedDefaults,addDefaults,modified,accept_bind,typeWord_iff,parameters_iff,extension_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨kw,(⟨no,_,_,fields,_,add,rfl,rfl⟩ | ⟨colon,_,ty,rfl⟩)⟩
    · exact .named kw no fields add
    · exact .fallback kw colon ty
  · intro h
    cases h with
    | fallback kw colon ty => exact ⟨kw,.inr ⟨colon,_,ty,rfl⟩⟩
    | named kw no fields add => exact ⟨kw,.inl ⟨no,_,_,fields,_,add,rfl,rfl⟩⟩

def Scanned (path : String) (line : Nat) (text : String) (ts : Array Token) :=
  Grammar.Lexer.Scan true path (.atPosition line 1) text.toList (.ok ts.toList)

open Vive.Source (ArithmeticMode)
open Vive.Surface.Frame.Logical (typePolicy readTypePolicy placeSettings readPlaceSettings)

def PolicyTail (s : Cursor) (mode : ArithmeticMode) (t : Cursor) :=
  let ambient := (token (advance s)).text == "ambient"
  let end_ := if ambient then advance (advance s) else advance s
  ArithmeticMode.read? (token s).text ambient = some mode ∧ (token end_).text = "<eof>" ∧ advance end_ = t

theorem policy_tail_iff {m : ArithmeticMode} : Reads Vive.Surface.Frame.Logical.policySuffix s m t ↔ PolicyTail s m t := by
  by_cases h : (token (advance s)).text = "ambient"
  · cases e : ArithmeticMode.read? (token s).text true <;>
      simp [Vive.Surface.Frame.Logical.policySuffix,PolicyTail,h,e,accept_bind,and_assoc,eq_comm,and_comm]
  · have no : ((token (advance s)).text == "ambient") = false := by simp [h]
    cases e : ArithmeticMode.read? (token s).text false <;>
      simp [Vive.Surface.Frame.Logical.policySuffix,PolicyTail,no,h,e,accept_bind,and_assoc]
    all_goals simp only [and_assoc,and_comm,and_left_comm]

def Policy (s : Cursor) (ty : String) (mode : ArithmeticMode) (t : Cursor) :=
  (token s).text = "defaults" ∧ ∃ u, TypeWord ["checked","wrapping"] (advance s) ty u ∧ PolicyTail u mode t

theorem policy_iff {mode : ArithmeticMode} : Reads typePolicy s (ty,mode) t ↔ Policy s ty mode t := by
  simp [typePolicy,Policy,typeWord_iff,policy_tail_iff,and_assoc,exists_and_left]
  intro _
  constructor
  · rintro ⟨_,u,x,y,rfl⟩; exact ⟨u,x,y⟩
  · rintro ⟨u,x,y⟩; exact ⟨ty,u,x,y,rfl⟩

def PolicyRow (path : String) (line : Nat) (text ty : String) (mode : ArithmeticMode) :=
  ∃ ts t, Scanned path line text ts ∧ Policy {path,tokens := ts} ty mode t

theorem read_policy_iff {mode : ArithmeticMode} : readTypePolicy path line text = .ok (ty,mode) ↔ PolicyRow path line text ty mode := by
  simp only [readTypePolicy,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff,Prod.exists,finish_iff,
    pure,Except.pure,Except.ok.injEq,policy_iff,PolicyRow,Scanned,exists_and_right,exists_and_left,exists_eq_right,Prod.mk.injEq]

def Settings (known : PlaceTypes) (s : Cursor) (out : PlaceTypes × Option ArithmeticMode) (t : Cursor) :=
  ((token s).text = "defaults" ∧ ∃ ty mode, Policy s ty mode t ∧ ({known with defaultType := some ty}, some mode) = out) ∨
  ((token s).text ≠ "defaults" ∧ ∃ d, Places known s d t ∧ (d, none) = out)

theorem settings_iff : Reads (placeSettings known) s out t ↔ Settings known s out t := by
  by_cases kw : (token s).text = "defaults" <;>
    simp [placeSettings,Settings,kw,Prod.exists,policy_iff,places_iff,and_assoc,exists_and_left]

def SettingsRow (path : String) (line : Nat) (text : String) (known : PlaceTypes) (out : PlaceTypes × Option ArithmeticMode) :=
  ∃ ts t, Scanned path line text ts ∧ Settings known {path,tokens := ts} out t

theorem read_settings_iff : readPlaceSettings path line text known = .ok out ↔ SettingsRow path line text known out := by
  simp only [readPlaceSettings,except_bind_ok,lexFrame,Grammar.Lexer.lexMixed_ok_iff,Prod.exists,finish_iff,
    pure,Except.pure,Except.ok.injEq,settings_iff,SettingsRow,Scanned,exists_and_right,exists_and_left,exists_eq_right]

def Defaults (path : String) (line : Nat) (text : String) (known result : PlaceTypes) :=
  ∃ mode, SettingsRow path line text known (result,mode)

theorem defaults_iff : placeTypes path line text known = .ok result ↔ Defaults path line text known result := by
  simp only [placeTypes,except_bind_ok,Prod.exists,read_settings_iff,Defaults,pure,Except.pure,Except.ok.injEq,
    exists_and_right,exists_and_left,exists_eq_right]

theorem Defaults.preserves {n : String} (h : Defaults path line text known result) (prior : known.named[n]? = some ty) :
    result.named[n]? = some ty := by
  obtain ⟨_,_,_,_,r⟩ := h
  rcases r with ⟨_,_,_,_,eq⟩ | ⟨_,_,r,eq⟩
  · cases eq; exact prior
  · cases eq
    cases r with
    | fallback => exact prior
    | named _ _ _ add => exact add.earlier prior

end ViveProofs.Parser.Headers
