-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Header
import ViveProofs.Parser.Family.Endpoint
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

private theorem separator_end (sep : Separator lines scalar s false t) : Closing "]" t := by
  unfold Separator at sep
  split at sep
  next mark => exact ⟨s,mark,sep.2⟩
  next =>
    split at sep <;> try cases sep.1
    split at sep
    next mark =>
      simp only [Bool.and_eq_true,beq_iff_eq] at mark
      exact ⟨advance s,mark.2,sep.2.2⟩
    next => cases sep.2.1

theorem Series.closing (h : Series r sep s xs t) : ∃ u, sep u false t := by
  induction h with
  | last _ end_ => exact ⟨_,end_⟩
  | next _ _ _ ih => exact ih

def ClosedAt (t : Cursor) := ∃ word, Closing word t ∧ word ≠ "<eof>"

private theorem numericClosed (h : NumericBound scope s n) : ClosedAt (advance s) := by
  refine ⟨_,⟨_,rfl,rfl⟩,?_⟩
  intro bad
  have invalid : Vive.Identifier.valid "<eof>" = false := by decide +kernel
  have no : "<eof>".front.isDigit = false := by decide +kernel
  cases scope <;> simp [NumericBound,bad,invalid,no] at h

private theorem boundClosed (h : RangeBound scope s n) : ClosedAt (afterBound scope s) := by
  cases scope with
  | none => exact numericClosed h
  | some env =>
    cases k : Frame.Family.Range.extra? s.tokens s.pos with
    | none =>
      have num : NumericBound (some env) s n := by simpa [RangeBound,k] using h
      simpa [afterBound,rangeWidth,Frame.Family.boundExtra?,k,advance] using numericClosed num
    | some extra =>
      obtain ⟨t,hit,plain⟩ := extra_end k
      let last := {s with pos:=s.pos+extra}
      refine ⟨t.text,⟨last,?_,?_⟩,plain⟩
      · simp [last,token,hit]
      · simp [advance,last,afterBound,rangeWidth,Frame.Family.boundExtra?,k,Nat.add_assoc]

private theorem namedClosed (label : CatalogLabel s) : ClosedAt (advance s) := by
  have h := label.physical
  refine ⟨_,⟨_,rfl,rfl⟩,?_⟩
  intro bad
  have plain : ¬Vive.Identifier.privateName (token s).text := by rw [bad]; decide +kernel
  have invalid : Vive.Identifier.valid "<eof>" true = false := by decide +kernel
  have first : "<eof>".front ≠ '`' := by decide +kernel
  simp [CatalogLabel,operandName_self _ plain,Vive.Surface.Token.unquoted,bad,first,
    ←Grammar.Lexical.name_iff,invalid] at h

private theorem fieldsClosed (h : Links (fun s _ => CatalogLabel s) s xs t) (first : ClosedAt s) : ClosedAt t := by
  induction h with
  | stop => exact first
  | cons _ name _ ih => exact ih (namedClosed name)

theorem Header.ends (h : Header scope s f t) : ClosedAt t := by
  obtain ⟨_,_,_,v,_,head,_,tb,_⟩ := h
  rcases tb.kind with count | lit | ⟨_,rfl,_,_,_,_,path,tail,_⟩
  · obtain ⟨_,_,_,_,_,high,rfl,_⟩ := count
    exact boundClosed high
  · refine ⟨"]",?_,by decide⟩
    have values := lit.2
    split at values
    next close => exact ⟨_,close,values.2⟩
    next =>
      obtain ⟨u,end_⟩ := values.closing
      exact separator_end end_
  · unfold Opened at tail
    split at tail
    · exact ⟨")",⟨_,tail.2.2.1,tail.2.2.2⟩,by decide⟩
    · obtain ⟨_,rfl⟩ := tail
      unfold RowPath at path
      split at path
      · rename_i packed
        rw [←path.2]
        refine ⟨_,⟨_,rfl,rfl⟩,?_⟩
        intro bad
        rw [bad] at packed
        exact (by decide +kernel : ¬Vive.Surface.Frame.Family.pathCell "<eof>" true) packed
      obtain ⟨named,_,fields,_⟩ := path
      exact fieldsClosed fields (namedClosed named)

def Whole {α} (syntax_ : Reading α) (path : String) (ts : Array Token) (value : α) :=
  ∃ t, syntax_ {path,tokens:=ts} value t ∧ t.pos+1=ts.size

theorem whole_closed {p : Parse α} {spec : Reading α}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t)
    (ends_ : ∀ {t}, spec {path,tokens:=ts} v t → Span {path,tokens:=ts} t ∧ ClosedAt t)
    (term : Terminal ts) :
    (∃ u, Pass.finish (p <* expect "<eof>") {path,tokens:=ts} = .ok (v,u)) ↔ Whole spec path ts v := by
  simp only [end_check,read]
  constructor
  · rintro ⟨_,t,h,marker,_⟩
    obtain ⟨span,_,close,plain⟩ := ends_ h
    exact ⟨t,h,(close.last plain span term).mp marker⟩
  · rintro ⟨t,h,pos⟩
    obtain ⟨span,_,close,plain⟩ := ends_ h
    exact ⟨advance t,t,h,(close.last plain span term).mpr pos,rfl⟩

theorem whole_iff {p : Parse α} {spec : Reading α} {word : String}
    (read : ∀ {s x t}, Reads p s x t ↔ spec s x t)
    (ends_ : ∀ {s t}, spec s v t → Span s t ∧ Closing word t) (plain : word ≠ "<eof>")
    (term : Terminal ts) :
    (∃ u, Pass.finish (p <* expect "<eof>") {path,tokens:=ts} = .ok (v,u)) ↔ Whole spec path ts v :=
  whole_closed read (fun h => ⟨(ends_ h).1,word,(ends_ h).2,plain⟩) term

theorem whole_header (term : Terminal ts) :
    (∃ u, Pass.finish (Frame.familyHeader scope <* expect "<eof>") {path,tokens:=ts} = .ok (f,u)) ↔
      Whole (Header scope) path ts f :=
  whole_closed header_iff (fun h => ⟨h.span.1,h.ends⟩) term

end ViveProofs.Parser.Family
