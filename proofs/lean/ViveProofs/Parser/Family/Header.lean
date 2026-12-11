-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Counted

/-! Exact syntax and cursor boundary of a static family selection.
    Bound names are distinct, every row has the same width, and
    an index is the row's position in the selected table. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.Family (Binders)

def noOrdinal (tuple : Bool) (s : Cursor) := tuple || (token s (if (token s).text == "{" then 3 else 1)).text != ","

def Ordinal (tuple joined : Bool) (s : Cursor) (index : Option String) (t : Cursor) :=
  if noOrdinal tuple s then none = index ∧ s = t
  else ∃ name u, Binder joined s name u ∧ (token u).text = "," ∧ some name = index ∧ advance u = t

theorem ordinal_iff : Reads (Frame.Family.index? tuple joined) s index t ↔ Ordinal tuple joined s index t := by
  simp only [Frame.Family.index?,Ordinal,reads_bind,reads_peek,reads_peekAt,reads_pure,reads_ite,
    reads_expect,binder_iff,and_assoc,exists_and_left,exists_eq_left']
  by_cases no : noOrdinal tuple s
  all_goals unfold noOrdinal at no
  all_goals simp only [noOrdinal,no,if_true,if_false] <;> simp

theorem Ordinal.span (h : Ordinal tuple joined s index t) : Span s t := by
  unfold Ordinal at h
  split at h
  · rw [←h.2]; exact .refl
  · obtain ⟨_,_,name,_,_,rfl⟩ := h
    exact name.span.1.trans .advance

def Head (joined : Bool) (s : Cursor) (b : Binders) (t : Cursor) :=
  ∃ u v, Probe true "(" s b.tuple u ∧ Ordinal b.tuple joined u b.index? v ∧
    Parameters b.tuple v b.fields.toList t joined true ∧ b.fresh

theorem head_iff : Reads (Frame.Family.binders joined) s b t ↔ Head joined s b t := by
  have op : ∀ {a b c}, Reads (accept "(") a b c ↔ Probe true "(" a b c := by
    intro a b c; exact probe_iff (enabled:=true)
  have finish (b : Binders) (s t : Cursor) (v : Binders) :
      Reads (do
        unless b.fresh do syntaxError (← peek) "duplicate family parameter"
        return b) s v t ↔ b.fresh ∧ b = v ∧ s = t := by
    by_cases ok : b.fresh <;> simp [ok]
  simp only [Frame.Family.binders,Head,reads_bind,op,ordinal_iff,parameters_iff,finish]
  constructor
  · rintro ⟨_,u,a,_,v,pos,_,_,names,ok,rfl,rfl⟩
    exact ⟨u,v,a,pos,names,ok⟩
  · rintro ⟨u,v,a,pos,names,ok⟩
    exact ⟨b.tuple,u,a,b.index?,v,pos,b.fields,t,names,ok,rfl,rfl⟩

theorem Head.span (h : Head joined s b t) : Span s t ∧ s.pos < t.pos := by
  obtain ⟨u,v,op,ord,p,_⟩ := h
  have rest := op.span.trans ord.span
  exact ⟨rest.trans p.span.1,Nat.lt_of_le_of_lt rest.2 p.span.2⟩

theorem Head.fields (h : Head joined s b t) : 0 < b.fields.size := by
  obtain ⟨_,_,_,_,names,_⟩ := h
  exact List.length_pos_iff.mpr names.nonempty

theorem Head.names (h : Head joined s b t) : (b.names.toList.filter (· != "_")).Nodup ∧ 0 < b.names.size := by
  have pos := h.fields
  obtain ⟨_,_,_,_,p,ok⟩ := h
  cases i : b.index? with
  | none => simpa [Binders.names,i,Frame.Family.boundNames] using And.intro p.distinct pos
  | some key =>
    simp only [Binders.fresh,i,Option.isNone_some,Bool.false_or,CoreSyntax.allDistinct_iff] at ok
    unfold List.Nodup at ok
    rw [List.pairwise_map] at ok
    exact ⟨ok.imp (by intro a b ne eq; exact ne (congrArg _ eq)),by simp [Binders.names,i]; omega⟩

theorem row_position (b : Binders) (picked : row ∈ (b.family rows).rows.toList) :
    ∃ (i : Nat) (live : i < rows.size), row = if b.index?.isSome then #[toString i] ++ rows[i] else rows[i] := by
  unfold Binders.family at picked
  by_cases numbered : b.index?.isSome <;> simp only [numbered,if_true,if_false] at picked ⊢
  · obtain ⟨i,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp picked)
    rw [Array.getElem_mapIdx] at eq
    exact ⟨i,by simpa using live,eq.symm⟩
  · obtain ⟨i,live,eq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp picked)
    exact ⟨i,live,eq.symm⟩

def LoopHead (joined splice : Bool) (s : Cursor) (b : Binders) (t : Cursor) :=
  (token s).text = "static" ∧ (token (advance s)).text = (if splice then "expand" else "for") ∧
    ∃ u, Head joined (advance (advance s)) b u ∧ (token u).text = "in" ∧ advance u = t

theorem loopHead_iff : Reads (Frame.Family.loopHead joined splice) s b t ↔ LoopHead joined splice s b t := by
  simp [Frame.Family.loopHead,head_iff,LoopHead,and_assoc,exists_and_left]
  intro _ _
  constructor
  · rintro ⟨_,u,head,mark,next_,rfl⟩; exact ⟨u,head,mark,next_⟩
  · rintro ⟨u,head,mark,next_⟩; exact ⟨b,u,head,mark,next_,rfl⟩

def Header (scope : Option Frame.Family.Scope) (s : Cursor) (f : Frame.Family) (t : Cursor) (splice := false) :=
  (token s).text = "static" ∧ (token (advance s)).text = (if splice then "expand" else "for") ∧
    ∃ b v rows, Head scope.isSome (advance (advance s)) b v ∧ (token v).text = "in" ∧
      SelectRows scope b.tuple b.fields.size (advance v) rows t ∧ f = b.family rows

theorem header_iff : Reads (Frame.familyHeader scope splice) s f t ↔ Header scope s f t splice := by
  simp only [Frame.familyHeader,reads_bind,loopHead_iff,selectRows_iff,reads_pure,Header,LoopHead]
  constructor
  · rintro ⟨b,_,⟨start,loop,v,h,mark,rfl⟩,rows,_,table,rfl,rfl⟩
    exact ⟨start,loop,b,v,rows,h,mark,table,rfl⟩
  · rintro ⟨start,loop,b,v,rows,h,mark,table,rfl⟩
    exact ⟨b,_,⟨start,loop,v,h,mark,rfl⟩,rows,t,table,rfl,rfl⟩

theorem Header.names (h : Header scope s f t splice) : (f.names.toList.filter (· != "_")).Nodup ∧ 0 < f.names.size := by
  obtain ⟨_,_,_,_,_,head,_,_,rfl⟩ := h
  exact head.names

theorem Header.width (h : Header scope s f t splice) (present : row ∈ f.rows.toList) : row.size = f.names.size := by
  obtain ⟨_,_,b,_,rs,head,_,table,rfl⟩ := h
  obtain ⟨i,live,rfl⟩ := row_position b present
  have width := table.width head.fields (Array.mem_toList_iff.mpr (Array.getElem_mem live))
  cases val : b.index? <;> simp [Binders.family,Binders.names,val,width]

theorem Header.span (h : Header scope s f t splice) : Span s t ∧ s.pos + 5 ≤ t.pos := by
  obtain ⟨_,_,_,v,_,head,_,tb,_⟩ := h
  obtain ⟨table,lt⟩ := tb.span head.fields
  obtain ⟨names,advance_⟩ := head.span
  refine ⟨(Span.advance.trans .advance).trans (names.trans (Span.advance.trans table)),?_⟩
  change v.pos+1 < t.pos at lt
  change s.pos+1+1 < v.pos at advance_
  omega

end ViveProofs.Parser.Family
