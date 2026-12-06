-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Row

/-! A template takes a scalar cell or an ordered table of scalar and
    tuple rows. Delimiters preserve the row boundaries in the binding. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (grouped argument)

def Grouped (l r : String) (item : Reading String) (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = l then
    if l = "[" ∧ (token (advance s)).text = r then
      l ++ r = v ∧ advance (advance s) = t
    else ∃ xs u, Series item (Probe true ",") (advance s) xs u ∧
      (token u).text = r ∧ l ++ String.intercalate "," xs ++ r = v ∧ advance u = t
  else Value s v t

theorem grouped_iff (read : ∀ {s w t}, Reads parser s w t ↔ item s w t) :
    Reads (grouped l r parser) s v t ↔ Grouped l r item s v t := by
  unfold grouped Grouped
  by_cases left : (token s).text = l
  · by_cases empty : l = "[" ∧ (token (advance s)).text = r
    · simp [left,empty.1,empty.2,and_assoc,exists_and_left]; exact and_comm
    · have comma : ∀ {s w t}, Reads (accept ",") s w t ↔ Probe true "," s w t := by
        intro s w t; exact probe_iff (enabled:=true)
      simp [left,empty,series_as read comma,and_assoc,exists_and_left]
      constructor
      · rintro ⟨xs,u,hs,close,after_,eq⟩
        exact ⟨xs.toList,u,hs,close,eq,after_⟩
      · rintro ⟨xs,u,hs,close,eq,after_⟩
        exact ⟨xs.toArray,u,hs,close,after_,eq⟩
  · simp [left,value_iff]

theorem Grouped.span (h : Grouped l r item s v t)
    (moves : ∀ {s w t}, item s w t → Span s t ∧ s.pos < t.pos) :
    Span s t ∧ s.pos < t.pos := by
  unfold Grouped at h
  split at h
  · split at h
    · rw [←h.2]; exact ⟨Span.advance.trans .advance,by simp [advance]; omega⟩
    · obtain ⟨_,u,xs,_,_,rfl⟩ := h
      have tail := (xs.span moves (fun h => h.span)).1.trans .advance
      exact ⟨Span.advance.trans tail,tail.2⟩
  · exact h.span

abbrev Argument := Grouped "[" "]" (Grouped "(" ")" Value)
abbrev Actuals := Entries Argument

theorem argument_iff : Reads argument s v t ↔ Argument s v t :=
  grouped_iff (grouped_iff value_iff)

theorem Argument.progress (x : Argument s v t) : Span s t ∧ s.pos < t.pos :=
  x.span (fun r => r.span Value.span)

theorem Actuals.span (h : Actuals flag s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons mark v _ ih => exact mark.span.trans (v.progress.1.trans ih)

theorem actuals_iff :
    Reads (Frame.Family.cells argument n #[]) s xs t ↔ Actuals false s xs.toList t ∧ xs.size = n :=
  entries_iff argument_iff

namespace Marks
open Frame (RowOrigin LocalKeys LocalMarks)

def Value (row : RowOrigin) (s : Cursor) (v : String × LocalMarks) (t : Cursor) :=
  Argument s v.1 t ∧ v.2 = Frame.DeclarationFamily.marks row s t

theorem value_iff : Reads (Frame.DeclarationFamily.markedArgument row) s v t ↔ Value row s v t := by
  cases v
  simp [Frame.DeclarationFamily.markedArgument,Value,argument_iff,and_assoc,
    exists_and_left,eq_comm]
  constructor
  · rintro ⟨_,_,a,rfl,rfl,h⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩; exact ⟨_,_,a,rfl,rfl,h⟩

theorem unmarked (h : Entries (Value row) flag s xs t) : Actuals flag s (xs.map Prod.fst) t := by
  induction h with
  | nil => exact .nil
  | cons comma item _ ih => exact .cons comma item.1 ih

def keys (parameters : Array String) (xs : List (String × LocalMarks)) :=
  (parameters.toList.zip xs).filterMap fun (param,_,roles) =>
    if roles.isEmpty then none else some (param,roles)

def Issued (origin : Option RowOrigin) (params : Array String) (s : Cursor) (values : List String)
    (out : LocalKeys) (t : Cursor) : Prop :=
  match origin with
  | none => out = []
  | some row => ∃ xs, Entries (Value row) false s xs t ∧ values = xs.map Prod.fst ∧ out = keys params xs

theorem supplied_iff : Reads (Frame.DeclarationFamily.actuals params origin) s (vs,marks) t ↔
    Actuals false s vs.toList t ∧ vs.size = params.size ∧ Issued origin params s vs.toList marks t := by
  cases origin with
  | none =>
    simp [Frame.DeclarationFamily.actuals,actuals_iff,Issued,and_assoc,exists_and_left,eq_comm]
    constructor
    · rintro ⟨_,a,len,rfl,h⟩; exact ⟨a,len,h⟩
    · rintro ⟨a,len,h⟩; exact ⟨_,a,len,rfl,h⟩
  | some row =>
    simp only [Frame.DeclarationFamily.actuals,reads_bind,reads_pure,Prod.mk.injEq,entries_iff value_iff,
      and_assoc,exists_and_left,Issued]
    constructor
    · rintro ⟨xs,u,hs,n,rfl,rfl,rfl⟩
      exact ⟨by simpa using unmarked hs,by simpa,_,hs,by simp,rfl⟩
    · rintro ⟨_,len,xs,hs,eq,marks⟩
      exact ⟨xs.toArray,t,by simpa,by simp [←len,←Array.length_toList,eq],Array.toList_inj.mp (by simp [eq]),by simpa [keys] using marks.symm,rfl⟩

end Marks

end ViveProofs.Parser.Family
