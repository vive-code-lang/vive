-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Terminal

/-! A parser ending in an ordinary delimiter has a live next
    position. On a scanned input an EOF check then specifies exact
    consumption of the entire header. -/
namespace ViveProofs.Parser.Family
open Vive.Surface

def Closing (word : String) (t : Cursor) := ∃ u, (token u).text = word ∧ advance u = t

theorem Closing.last (h : Closing word t) (plain : word ≠ "<eof>") (origin : Span s t) (term : Terminal s.tokens) :
    (token t).text = "<eof>" ↔ t.pos+1 = s.tokens.size := by
  obtain ⟨u,right,rfl⟩ := h
  have after_ := term.next origin
  have input : Terminal u.tokens := after_
  have before_ : ¬u.tokens.size ≤ u.pos+1 := by rw [←input.marker,right]; exact plain
  rw [after_.marker]
  have same : u.tokens = s.tokens := origin.tokens
  change u.tokens.size ≤ u.pos+1+1 ↔ u.pos+1+1 = s.tokens.size
  rw [←same]
  omega

private theorem separator_end (sep : Separator lines s false t) : Closing "]" t := by
  unfold Separator at sep
  split at sep
  next mark => exact ⟨s,mark,sep.2⟩
  next =>
    split at sep
    next mark =>
      simp only [Bool.and_eq_true,beq_iff_eq] at mark
      exact ⟨advance s,mark.2,sep.2.2⟩
    next => cases sep.2.1

theorem Series.closing (h : Series r sep s xs t) : ∃ u, sep u false t := by
  induction h with
  | last _ end_ => exact ⟨_,end_⟩
  | next _ _ _ ih => exact ih

theorem Header.ends (h : Header none s f t) : Closing "]" t := by
  obtain ⟨_,_,_,_,_,_,_,_,lit|⟨_,impossible,_⟩⟩ := h
  · have values := lit.2
    split at values
    next close => exact ⟨_,close,values.2⟩
    next =>
      obtain ⟨u,end_⟩ := values.closing
      exact separator_end end_
  · cases impossible

def Whole {α} (syntax_ : Reading α) (path : String) (ts : Array Token) (value : α) :=
  ∃ t, syntax_ {path,tokens:=ts} value t ∧ t.pos+1=ts.size

private theorem end_check {p : Parse α} :
    Pass.finish (p <* expect "<eof>") s = .ok (v,u) ↔
      ∃ t, Reads p s v t ∧ (token t).text = "<eof>" ∧ advance t = u := by
  rw [Parser.finish_iff]
  change Reads (p >>= fun x => expect "<eof>" >>= fun _ => pure x) s v u ↔ _
  simp [and_assoc,exists_and_left]
  constructor
  · rintro ⟨_,t,parsed,mark,next_,rfl⟩; exact ⟨t,parsed,mark,next_⟩
  · rintro ⟨t,h,mark,next_⟩; exact ⟨v,t,h,mark,next_,rfl⟩

theorem whole_iff {p : Parse α} {spec : Reading α} {word : String}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t)
    (ends_ : ∀ {s x t}, spec s x t → Span s t ∧ Closing word t) (plain : word ≠ "<eof>")
    (term : Terminal ts) :
    (∃ u, Pass.finish (p <* expect "<eof>") {path,tokens:=ts} = .ok (v,u)) ↔ Whole spec path ts v := by
  simp only [end_check,read]
  constructor
  · rintro ⟨_,t,h,marker,_⟩
    obtain ⟨span,close⟩ := ends_ h
    exact ⟨t,h,(close.last plain span term).mp marker⟩
  · rintro ⟨t,h,pos⟩
    obtain ⟨span,close⟩ := ends_ h
    exact ⟨advance t,t,h,(close.last plain span term).mpr pos,rfl⟩

theorem whole_header (term : Terminal ts) :
    (∃ u, Pass.finish (Frame.familyHeader none <* expect "<eof>") {path,tokens:=ts} = .ok (f,u)) ↔
      Whole (Header none) path ts f :=
  whole_iff header_iff (fun h => ⟨h.span.1,h.ends⟩) (by decide) term

end ViveProofs.Parser.Family
