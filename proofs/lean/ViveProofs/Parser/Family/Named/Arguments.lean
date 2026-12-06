-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Reader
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

open Frame.DeclarationFamily (composed? namePart? namePiece)
open Layout.Template

inductive NamePart (ts : Array Token) (i : Nat) : Nat → String → Prop
  | plain (live : i < ts.size) (word : Vive.Identifier.valid ts[i]!.text) : NamePart ts i (i+1) ts[i]!.text
  | joined (start : Starts ts i) (span : Joined ts i j) (pieces : ts.all namePiece i j) :
      NamePart ts i j (Layout.Template.spelling ts i j)

theorem NamePart.bounds (h : NamePart ts i j w) : i < j ∧ j ≤ ts.size := by
  cases h with
  | plain live _ => exact ⟨by omega,live⟩
  | joined _ span _ => exact span.bounds

private theorem namePart (h : namePart? ts i = some (j,w)) : NamePart ts i j w := by
  unfold namePart? at h
  by_cases live : i < ts.size
  · obtain ⟨k,tok,e⟩ := Layout.Template.Entry.exists_ ts live
    rw [if_pos live,e.read] at h
    cases e with
    | plain =>
      simp at h
      obtain ⟨id,rfl,rfl⟩ := h
      exact .plain live id
    | name start span =>
      obtain ⟨_,_,_,_⟩ := span.hole start
      simp [show k ≠ i+1 by omega] at h
      obtain ⟨checks,rfl,rfl⟩ := h
      exact .joined start span checks
  · simp [live] at h

inductive Composed (ts : Array Token) (i : Nat) : Nat → String → Prop
  | single (part : NamePart ts i j w) : Composed ts i j w
  | qualified (head : NamePart ts i j a) (mark : ts[j]!.text = ":") (colon : ts[j+1]!.text = ":")
      (member : NamePart ts (j+2) k b) : Composed ts i k (a ++ "::" ++ b)

theorem composed (h : composed? ts i = some (end_,v)) : Composed ts i end_ v := by
  unfold composed? at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some.mp h
  obtain ⟨⟨j,w⟩,head,h⟩ := Option.bind_eq_some.mp h
  have first := namePart head
  dsimp only at h
  split at h
  · rename_i marks
    obtain ⟨⟨k,m⟩,part,h⟩ := Option.bind_eq_some.mp h
    have member := namePart part
    have bound := member.bounds
    have a : j < ts.size := by omega
    have b : j+1 < ts.size := by omega
    simp only [getElem?_pos ts j a,getElem?_pos ts (j+1) b,Option.any_some,Bool.and_eq_true,beq_iff_eq,
      ←getElem!_pos ts j a,←getElem!_pos ts (j+1) b] at marks
    cases Option.some.inj h
    exact .qualified first marks.1 marks.2 member
  · simp only [pure_bind] at h
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
    cases Option.some.inj eq
    exact .single first

theorem Composed.progress (h : Composed ts i j w) : i < j := by
  cases h with
  | single part => exact part.bounds.1
  | qualified head _ _ member => have := head.bounds; have := member.bounds; omega

def MoreCells (s : Cursor) (b : Bool) (t : Cursor) :=
  ((token s).text != "," && (token s).text != "]" && (token s).text != "<eof>") = b ∧ s = t

theorem moreCells_iff : Reads Frame.DeclarationFamily.moreCells s b t ↔ MoreCells s b t := by
  simp [Frame.DeclarationFamily.moreCells,MoreCells,and_assoc,exists_and_left,and_comm]

def ArgumentRow (s : Cursor) (v : String) (t : Cursor) :=
  if (token s).text = "(" then Grouped "(" ")" Value s v t
  else ∃ cells, Series Value MoreCells s cells t ∧ " ".intercalate cells = v

theorem argumentRow_iff : Reads Frame.DeclarationFamily.argumentRow s v t ↔ ArgumentRow s v t := by
  unfold Frame.DeclarationFamily.argumentRow ArgumentRow
  by_cases group : (token s).text = "("
  · simp [group,grouped_iff value_iff,and_assoc,exists_and_left]
  · simp [group,series_as value_iff moreCells_iff,and_assoc,exists_and_left]
    constructor
    · rintro ⟨xs,h,eq⟩; exact ⟨xs.toList,h,eq⟩
    · rintro ⟨xs,h,eq⟩; exact ⟨xs.toArray,h,eq⟩

theorem ArgumentRow.span (h : ArgumentRow s v t) : Span s t ∧ s.pos < t.pos := by
  unfold ArgumentRow at h
  split at h
  · exact h.span Value.span
  · obtain ⟨_,xs,_⟩ := h
    exact xs.span Value.span fun a => a.2 ▸ Span.refl

def Argument (packed : Bool) (s : Cursor) (v : String) (t : Cursor) :=
  match composed? s.tokens s.pos with
  | some (j,w) => w = v ∧ {s with pos := j} = t
  | none => if packed then Grouped "[" "]" ArgumentRow s v t else Value s v t

abbrev Actuals (packed : Bool) := RowCells (Argument packed) packed

theorem argument_iff : Reads (argument packed) s v t ↔ Argument packed s v t := by
  simp only [argument,Argument,reads_bind,reads_get,and_assoc,exists_and_left,exists_eq_left']
  cases composed? s.tokens s.pos with
  | none =>
    cases packed
    · exact value_iff
    · exact grouped_iff argumentRow_iff
  | some part =>
    rcases part with ⟨j,w⟩
    change (EStateM.Result.ok w {s with pos := j} : EStateM.Result String Cursor String) = .ok v t ↔ _
    simp

theorem Argument.progress (x : Argument packed s v t) : Span s t ∧ s.pos < t.pos := by
  unfold Argument at x
  split at x
  · rename_i part
    obtain ⟨_,rfl⟩ := x
    have forward := (composed part).progress
    exact ⟨⟨rfl,Nat.le_of_lt forward⟩,forward⟩
  · cases packed
    · exact Value.span x
    · exact Grouped.span x ArgumentRow.span

theorem Actuals.span (h : Actuals packed flag s xs t) : Span s t := by
  induction h with
  | nil => exact .refl
  | cons mark v _ ih => exact mark.span.trans (v.progress.1.trans ih)

theorem actuals_iff :
    Reads (Frame.Family.cells (argument packed) n #[] packed) s xs t ↔ Actuals packed false s xs.toList t ∧ xs.size = n :=
  fields_iff argument_iff

namespace Marks
open Frame (RowOrigin LocalKeys LocalMarks)

def Value (packed : Bool) (row : RowOrigin) (s : Cursor) (v : String × LocalMarks) (t : Cursor) :=
  Argument packed s v.1 t ∧ v.2 = Frame.DeclarationFamily.marks row s t v.1

theorem value_iff : Reads (Frame.DeclarationFamily.markedArgument row packed) s v t ↔ Value packed row s v t := by
  cases v
  simp [Frame.DeclarationFamily.markedArgument,Value,argument_iff,and_assoc,
    exists_and_left,eq_comm]
  constructor
  · rintro ⟨_,_,a,rfl,rfl,h⟩; exact ⟨a,h⟩
  · rintro ⟨a,h⟩; exact ⟨_,_,a,rfl,rfl,h⟩

theorem unmarked (h : RowCells (Value packed row) packed flag s xs t) : Actuals packed flag s (xs.map Prod.fst) t := by
  induction h with
  | nil => exact .nil
  | cons comma item _ ih => exact .cons comma item.1 ih

def keys (parameters : Array String) (xs : List (String × LocalMarks)) :=
  (parameters.toList.zip xs).filterMap fun (param,_,roles) =>
    if roles.isEmpty then none else some (param,roles)

def Issued (packed : Bool) (origin : Option RowOrigin) (params : Array String) (s : Cursor) (values : List String)
    (out : LocalKeys) (t : Cursor) : Prop :=
  match origin with
  | none => out = []
  | some row => ∃ xs, RowCells (Value packed row) packed false s xs t ∧ values = xs.map Prod.fst ∧ out = keys params xs

theorem supplied_iff : Reads (Frame.DeclarationFamily.actuals params origin packed) s (vs,marks) t ↔
    Actuals packed false s vs.toList t ∧ vs.size = params.size ∧ Issued packed origin params s vs.toList marks t := by
  cases origin with
  | none =>
    simp [Frame.DeclarationFamily.actuals,actuals_iff,Issued,and_assoc,exists_and_left,eq_comm]
    constructor
    · rintro ⟨_,a,len,rfl,h⟩; exact ⟨a,len,h⟩
    · rintro ⟨a,len,h⟩; exact ⟨_,a,len,rfl,h⟩
  | some row =>
    simp only [Frame.DeclarationFamily.actuals,reads_bind,reads_pure,Prod.mk.injEq,fields_iff value_iff,
      and_assoc,exists_and_left,Issued]
    constructor
    · rintro ⟨xs,u,hs,n,rfl,rfl,rfl⟩
      exact ⟨by simpa using unmarked hs,by simpa,_,hs,by simp,rfl⟩
    · rintro ⟨_,len,xs,hs,eq,marks⟩
      exact ⟨xs.toArray,t,by simpa,by simp [←len,←Array.length_toList,eq],Array.toList_inj.mp (by simp [eq]),by simpa [keys] using marks.symm,rfl⟩

end Marks

end ViveProofs.Parser.Family
