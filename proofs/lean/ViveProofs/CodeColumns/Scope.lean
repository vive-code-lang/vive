-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Values
import ViveProofs.Codes.Qualified
import ViveProofs.Text.Qualified
import ViveProofs.Text.Suffix

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Grammar.Lexical (Name name_iff)
open Vive.Source (Line Declaration)
open Vive.Core.Result (bind_ok)

namespace Scope

abbrev Role := String × Bool
abbrev Field := String × Option Role

def Assign (raw : String) (field : Field) : Prop :=
  ∃ name ty, raw.splitOn ":" = [name,ty] ∧ field = (name ++ ":" ++ (storage ty).1, (storage ty).2)

def Select (role : Option Role) (raw out : String) : Prop :=
  match role with
  | none => out = raw
  | some (family,mask) =>
    if mask && raw == "0" then out = family ++ "::[]"
    else Name raw ∧ out = if mask then family ++ "::" ++ raw ++ ".mask" else family ++ "::" ++ raw

def MemberValue (codes : Codes) (f : String) (mask : Bool) (raw : String) (n : Nat) : Prop :=
  if mask then
    if raw == "0" then (codes.group? f).isSome ∧ n = 0
    else ∃ i, Codes.lookup codes f raw = some i ∧ i < 64 ∧ n = 1 <<< i
  else Codes.lookup codes f raw = some n

theorem storage_name (present : (storage ty).2 = some role) : Codes.FamilyName role.1 true := by
  simp only [storage] at present
  split at present
  · rename_i width tail parts
    split at present
    · rename_i ok
      have eq := Option.some.inj present
      rw [← eq, ← Codes.familyName_iff _ true]
      exact (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  · contradiction

theorem Assign.name (x : Assign raw col) (family : col.2 = some role) : Codes.FamilyName role.1 true := by
  obtain ⟨_,_,_,rfl⟩ := x
  exact storage_name family

theorem noDot (h : Name k) : '.' ∉ k.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide)

private theorem maskLabel (family : Codes.FamilyName f allow) (member : Name m) :
    CodeLabel.joined? (f ++ "::" ++ m ++ ".mask") = some ⟨f,m,0,.mask⟩ := by
  have suffix_ : Vive.Identifier.qualified (m ++ ".mask") = some (m,"mask") := by
    simpa [String.append_assoc] using Text.qualified_join (q:=m) (label:="mask") (by decide)
  have parts := Codes.parts family (member:=m ++ ".mask") (by simp; exact Codes.plain member)
  rw [String.append_assoc (f ++ "::")]
  simp [CodeLabel.joined?,parts,suffix_,show Vive.Source.labelName "mask" = "mask" from rfl,CodeRead.suffix?,Codes.literalLabel member,
    (name_iff _ true).mpr (Grammar.Lexer.name_hyphen member),guard]

private theorem emptyLabel (family : Codes.FamilyName f allow) : CodeLabel.joined? (f ++ "::[]") = none := by
  have parts : Codes.parts? (f ++ "::[]") = some (f,"[]") := by
    simpa [String.append_assoc] using Codes.parts family (member:="[]") (by decide)
  simp [CodeLabel.joined?,parts,Text.unqualified (s:="[]") (by decide),
    show Vive.Source.labelName "[]" = "[]" by decide,
    show Vive.Identifier.valid "[]" true = false by decide,guard]

theorem Select.meaning (x : Select (some (f,mask)) raw tagged) (family : Codes.FamilyName f allow) :
    Unsigned codes w tagged n ↔ MemberValue codes f mask raw n := by
  have clean : '"' ∉ tagged.toList := by
    have q : '"' ∉ f.toList :=
      family.hyphen.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide) (by decide)
    simp only [Select] at x
    split at x
    · subst tagged; simpa [String.toList] using q
    · obtain ⟨key,rfl⟩ := x
      cases mask <;> simp <;> exact ⟨q,(Codes.FamilyName.simple key).unquoted⟩
  have plain : ¬tagged.startsWith "be\"" := by
    intro prefix_
    obtain ⟨_,same⟩ := (Text.startsWith_iff ..).mp prefix_
    exact clean (by rw [same];simp)
  simp only [Unsigned,if_neg plain]
  cases mask
  · obtain ⟨member,rfl⟩ := x
    simp [Value,Codes.joined family member,MemberValue]
  · by_cases zero : raw = "0"
    · simp [Select,zero] at x
      subst tagged
      have post : (f ++ "::[]").endsWith "::[]" := (Text.endsWith_iff ..).mpr ⟨f.toList,by simp⟩
      have eq : (f ++ "::[]").toList = f.toList ++ [':',':','[',']'] := by simp
      have cut := Text.dropRight_of_append eq
      change (f ++ "::[]").dropRight 4 = f at cut
      simp [Value,emptyLabel family,post,cut,family.labelPath,MemberValue,zero]
    · simp only [Select,Bool.true_and,beq_iff_eq,zero,↓reduceIte] at x
      obtain ⟨member,rfl⟩ := x
      simp [Value,maskLabel family member,MemberValue,zero]

/-- A family cell encodes its selected member at the declared width. -/
theorem Select.value (x : Select (some (f,mask)) raw tagged) (family : Codes.FamilyName f allow) :
    cell codes site ⟨name,label,.unsigned w⟩ tagged = .ok out ↔
      ∃ n, MemberValue codes f mask raw n ∧ n < 2^w.bits ∧ out = toString n := by
  rw [number_iff]
  simp only [x.meaning family]

def field (site : Line) (text : String) : Except String Field := do
  let [name,ty] := text.splitOn ":" | invalidCodeRow site "expected a named code column"
  let (width,family) := storage ty
  return (name ++ ":" ++ width, family)

def item (site : Line) (scope : Option Role) (raw : String) : Except String String := do
  let some (family,mask) := scope | return raw
  if mask && raw == "0" then return family ++ "::[]"
  unless Vive.Identifier.valid raw do invalidCodeRow site s!"expected a member of '{family}', got '{raw}'"
  let key := family ++ "::" ++ raw
  return if mask then key ++ ".mask" else key

theorem field_iff : field site text = .ok col ↔ Assign text col := by
  unfold field Assign
  cases text.splitOn ":" with
  | nil => simp [invalidCodeRow,Vive.Surface.failAt]
  | cons name ts =>
    cases ts with
    | nil => simp [invalidCodeRow,Vive.Surface.failAt]
    | cons ty ts =>
      cases ts <;> simp [invalidCodeRow,Vive.Surface.failAt,pure,Except.pure,eq_comm,and_assoc]

theorem item_iff : item site f raw = .ok text ↔ Select f raw text := by
  cases f with
  | none => simp [item,Select,pure,Except.pure,eq_comm]
  | some role =>
    rcases role with ⟨family,mask⟩
    unfold item Select
    by_cases z : (mask && raw == "0") = true
    · simp [z,pure,Except.pure,eq_comm]
    · cases h : Vive.Identifier.valid raw
      · have bad : ¬Name raw := by rw [←name_iff,h]; decide
        simp [z,h,bad,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,pure,Except.pure]
      · have valid := (name_iff _).mp h
        simp [z,h,valid,eq_comm,pure,Except.pure,bind,Except.bind]

inductive Each (P : α → β → Prop) : List α → List β → Prop where
  | nil : Each P [] []
  | cons (value : P a b) (tail : Each P xs ys) : Each P (a::xs) (b::ys)

theorem Each.length (h : Each P xs ys) : ys.length = xs.length := by induction h <;> simp_all

theorem Each.get {P : α → β → Prop} {i : Nat} (h : Each P xs ys) (entry : xs[i]? = some v) : ∃ w, ys[i]? = some w ∧ P v w := by
  induction h generalizing i with
  | nil => simp at entry
  | cons p _ ih =>
    cases i
    · cases Option.some.inj entry; exact ⟨_,rfl,p⟩
    · apply ih entry

theorem map_iff {f : α → Except String β} (step : ∀ a b, f a = .ok b ↔ P a b) :
    List.mapM f xs = .ok ys ↔ Each P xs ys := by
  induction xs generalizing ys with
  | nil =>
    constructor
    · intro h; cases Except.ok.inj h; exact .nil
    · intro h; cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    constructor
    · intro h
      obtain ⟨_,hit,next⟩ := bind_ok h
      obtain ⟨_,tail,last⟩ := bind_ok next
      cases Except.ok.inj last
      exact .cons ((step ..).mp hit) (ih.mp tail)
    · intro h
      cases h with
      | cons first tail =>
        rw [(step ..).mpr first,ih.mpr tail]
        rfl

def position (fields : List Field) (i : Nat) := fields[i]?.bind Prod.snd
def expand (fields : List Field) (cell : String × Nat) := Select (position fields cell.2) cell.1
def cells (fields : List Field) (xs : List String) (ys : List String) := Each (expand fields) xs.zipIdx ys

theorem cells.get (ok : cells fields xs ys) (entry : xs[i]? = some raw) :
    ∃ w, ys[i]? = some w ∧ Select (position fields i) raw w := by
  have at_ : xs.zipIdx[i]? = some (raw,i) := by simp [entry]
  obtain ⟨w,eq,hit⟩ := Each.get ok at_
  exact ⟨w,eq,hit⟩

def Row (fields : List Field) (line_ next : Line) :=
  ∃ label xs ys, line_.words = label::xs ∧ cells fields xs ys ∧ next = line line_ (label::ys)

def Matrix (d : Declaration) (fields : List String) (out : Declaration) :=
  ∃ names rows, Each Assign fields names ∧ Each (Row names) (d.body.toList.drop 1) rows ∧
    out = {d with body := (line d.body[0]! ("columns" :: names.map Prod.fst) :: rows).toArray}

end Scope

end ViveProofs.CodeColumns
