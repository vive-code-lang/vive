-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Values
import ViveProofs.Codes.Qualified

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Grammar.Lexical (Name name_iff)
open Vive.Source (Line Declaration)
open Vive.Core.Result (bind_ok)

namespace Scope

abbrev Field := String × Option String

def Assign (raw : String) (field : Field) : Prop :=
  ∃ name ty, raw.splitOn ":" = [name,ty] ∧ field = (name ++ ":" ++ (storage ty).1, (storage ty).2)

def Select (family : Option String) (raw out : String) : Prop :=
  match family with
  | none => out = raw
  | some f => Name raw ∧ out = f ++ "::" ++ raw

theorem storage_name (present : (storage ty).2 = some f) : Name f := by
  simp only [storage] at present
  split at present
  · split at present
    · rename_i ok; cases Option.some.inj present
      exact (name_iff _).mp (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  · contradiction

theorem Assign.name (x : Assign raw col) (family : col.2 = some f) : Name f := by
  obtain ⟨_,_,_,rfl⟩ := x
  exact storage_name family

/-- Reading a named family cell through the ordinary unsigned
    column reader gives exactly its visible member’s wire value,
    with a checked width and its canonical decimal spelling. -/
theorem Select.value (x : Select (some f) raw tagged) (family : Name f) :
    cell codes site ⟨name,.unsigned w⟩ tagged = .ok out ↔
      ∃ n, Codes.lookup codes f raw = some n ∧ n < 2^w.bits ∧ out = toString n := by
  obtain ⟨valid,rfl⟩ := x
  rw [number_iff]
  simp only [Value,Codes.joined family valid]

def field (site : Line) (text : String) : Except String Field := do
  let [name,ty] := text.splitOn ":" | site.problem "expected a named code column"
  let (width,family) := storage ty
  return (name ++ ":" ++ width, family)

def item (site : Line) (scope : Option String) (raw : String) : Except String String := do
  let some family := scope | return raw
  unless Vive.Identifier.valid raw do site.problem s!"expected a member of '{family}', got '{raw}'"
  return family ++ "::" ++ raw

theorem field_iff : field site text = .ok col ↔ Assign text col := by
  unfold field Assign
  cases text.splitOn ":" with
  | nil => simp [Line.problem]
  | cons name ts =>
    cases ts with
    | nil => simp [Line.problem]
    | cons ty ts =>
      cases ts <;> simp [Line.problem,pure,Except.pure,eq_comm,and_assoc]

theorem item_iff : item site f raw = .ok text ↔ Select f raw text := by
  cases f with
  | none => simp [item,Select,pure,Except.pure,eq_comm]
  | some family =>
    unfold item Select
    cases h : Vive.Identifier.valid raw
    · have bad : ¬Name raw := by rw [←name_iff,h]; decide
      simp [h,bad,Line.problem,bind,Except.bind]
    · have valid := (name_iff _).mp h
      simp [h,valid,eq_comm,pure,Except.pure,bind,Except.bind]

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
