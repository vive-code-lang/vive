-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Attributes
import ViveProofs.Codes.CHeader.Block
import ViveProofs.CodeColumns.Matrix

namespace ViveProofs.Codes.CHeader

open Vive.Source (Declaration Line)
open Vive.Surface.Frame (CodeGroup Codes)
open Vive.Surface.Frame.CodeColumns (Column columns schema?)
open ViveProofs.CodeColumns (memberName)

abbrev Layout := Option (Array Column)

def layout? (d : Declaration) : Option Layout :=
  match schema? d with
  | none => some none
  | some _ => (columns d id).toOption.map some

def Row.entry (r : Row) := (r.name,r.tag)

/-- Connect a callback's arguments to the original member and lexical
    attributes. For a schema, the member tag is also its row index. -/
def FromRow (codes : Codes) (d : Declaration) (layout : Layout) (i : Nat) (declared : String × Nat) (r : Row) :=
  r.entry = declared ∧
    match layout with
    | none => r.attrs = []
    | some fields => ∃ line, d.body[i+1]? = some line ∧ r.tag = i ∧ memberName line = r.name ∧
        Attributes codes fields.toList line.words.tail r.attrs

private def row? (codes : Codes) (d : Declaration) (layout : Layout) (i : Nat) (entry : String × Nat) : Option Row :=
  match layout with
  | none => some ⟨entry.1,entry.2,[]⟩
  | some fields => do
    let line ← d.body[i+1]?
    guard (entry.2 = i ∧ memberName line = entry.1)
    let items ← attributes? codes line fields.toList line.words.tail
    return ⟨entry.1,entry.2,items⟩

private theorem row_iff : row? codes d layout i e = some r ↔ FromRow codes d layout i e r := by
  rcases e with ⟨name,tag⟩
  rcases r with ⟨a,n,attrs⟩
  cases layout with
  | none => simp [row?,FromRow,Row.entry,eq_comm,and_assoc]
  | some cols =>
    simp [row?,Option.bind_eq_some,guard,FromRow,Row.entry,attributes_iff]
    constructor
    · rintro ⟨line,raw,⟨pos,nm⟩,_,fields,rfl,rfl,rfl⟩
      exact ⟨⟨rfl,rfl⟩,line,raw,pos,nm,fields⟩
    · rintro ⟨⟨rfl,rfl⟩,line,raw,pos,nm,fields⟩
      exact ⟨line,raw,⟨pos,nm⟩,_,fields,rfl,rfl,rfl⟩

inductive Rows (codes : Codes) (d : Declaration) (layout : Layout) : Nat → List (String × Nat) → List Row → Prop
  | done : Rows codes d layout i [] []
  | next (one : FromRow codes d layout i entry row) (rest : Rows codes d layout (i+1) entries rows) :
      Rows codes d layout i (entry::entries) (row::rows)

def rows? (codes : Codes) (d : Declaration) (fields : Layout) (i : Nat) : List (String × Nat) → Option (List Row)
  | [] => some []
  | entry::rest => do
    let row ← row? codes d fields i entry
    return row :: (← rows? codes d fields (i+1) rest)

theorem rows_iff : rows? codes d fields i entries = some rs ↔ Rows codes d fields i entries rs := by
  constructor
  · induction entries generalizing i rs with
    | nil => intro got; cases Option.some.inj got; exact .done
    | cons entry rest ih =>
      simp only [rows?,bind,Option.bind_eq_some,row_iff]
      rintro ⟨_,one,_,read,eq⟩
      cases Option.some.inj eq
      exact .next one (ih read)
  · intro ok
    induction ok with
    | done => rfl
    | next entry _ ih => simp [rows?,row_iff.mpr entry,ih]

theorem Rows.entries (h : Rows codes d fields i xs rs) : rs.map Row.entry = xs := by
  induction h with
  | done => rfl
  | next one _ ih => simp only [List.map_cons,one.1,ih]

theorem Rows.entryAt {j : Nat} (h : Rows codes d fields i xs rs) (member : xs[j]? = some e) :
    ∃ row, rs[j]? = some row ∧ FromRow codes d fields (i+j) e row := by
  induction h generalizing j with
  | done => contradiction
  | next one _ ih =>
    cases j with
    | zero => cases Option.some.inj member; exact ⟨_,rfl,one⟩
    | succ j => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih member

end ViveProofs.Codes.CHeader
