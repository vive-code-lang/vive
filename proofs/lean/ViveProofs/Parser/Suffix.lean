-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Arguments
import ViveProofs.Parser.Path
import ViveProofs.Parser.Region

/-! Field selectors, indices, windows and propagation compose from left to right. -/
namespace ViveProofs.Parser

open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

def leadingDots (logical : Bool) (s : Cursor) := logical && (token s).text == ".."

theorem prefix_bind (next : Option Token → Parse α) :
    Reads (Vive.Surface.Parser.windowPrefix? logical >>= next) s x t ↔
      (leadingDots logical s ∧ Reads (next (some (token s))) (advance s) x t) ∨
      (leadingDots logical s = false ∧ Reads (next none) s x t) := by
  unfold Vive.Surface.Parser.windowPrefix?
  simp only [reads_bind,reads_ite,reads_take,reads_pure,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  simp only [show (logical && (token s).text == "..") = leadingDots logical s from rfl]
  cases leadingDots logical s <;> simp [and_assoc,exists_and_left]

def whole (logical : Bool) (s : Cursor) :=
  leadingDots logical s = true ∧ (token (advance s)).text = "]"

def plainIndex (logical : Bool) (s : Cursor) :=
  leadingDots logical s = false ∧ (logical = true → (token s).text ≠ "@")

/-- The data of a single selector, including the original location of
    its field name or opening bracket. -/
inductive Selector (logical : Bool) (child : ExprRule) (base : Expr) (s : Cursor) : ForInStep Expr → Cursor → Prop
  | mark (op : (token s).text = "?") : Selector logical child base s (.yield (.propagate (token s) base)) (advance s)
  | stop (boundary : (token s).text ≠ "." ∧ (token s).text ≠ "[" ∧ (token s).text ≠ "?") :
      Selector logical child base s (.done base) s
  | field (dot : (token s).text = ".")
      (name : Named (advance s) (token (advance s)).text)
      (pick : Applications.Selection logical child base (token (advance s)) (advance (advance s)) e t) :
      Selector logical child base s (.yield e) t
  | whole (bracket : (token s).text = "[") (dots : whole logical (advance s)) :
      Selector logical child base s
        (.yield (.window base (token s).toSite (.literal (token (advance s)) 0) (.name (token (advance s)))))
        (advance (advance (advance s)))
  | counted (bracket : (token s).text = "[") (dots : leadingDots logical (advance s))
      (written : (token (advance (advance s))).text ≠ "]")
      (count : child 1 (advance (advance s)) n u) (close : (token u).text = "]") :
      Selector logical child base s (.yield (.window base (token s).toSite (.literal (token (advance s)) 0) n)) (advance u)
  | tail (bracket : (token s).text = "[") (explicit : plainIndex logical (advance s))
      (first : child 1 (advance s) lo u) (dots : whole logical u) :
      Selector logical child base s (.yield (.window base (token s).toSite lo (.windowEnd (token u) (.name (token u)))))
        (advance (advance u))
  | interval (bracket : (token s).text = "[") (explicit : plainIndex logical (advance s))
      (first : child 1 (advance s) lo u) (dots : leadingDots logical u) (written : (token (advance u)).text ≠ "]")
      (last : child 1 (advance u) hi v) (close : (token v).text = "]") :
      Selector logical child base s (.yield (.window base (token s).toSite lo (.windowEnd (token u) hi))) (advance v)
  | address (bracket : (token s).text = "[") (mark : logical = true ∧ (token (advance s)).text = "@")
      (value : child 1 (advance (advance s)) ix u) (close : (token u).text = "]") :
      Selector logical child base s (.yield (.index base (token s).toSite (.unary (token (advance s)) ix))) (advance u)
  | index (bracket : (token s).text = "[") (explicit : plainIndex logical (advance s))
      (value : child 1 (advance s) ix u) (close : (token u).text = "]") :
      Selector logical child base s (.yield (.index base (token s).toSite ix)) (advance u)
  | window (bracket : (token s).text = "[") (explicit : plainIndex logical (advance s))
      (first : child 1 (advance s) lo u) (sep : (token u).text = if logical then "," else "..")
      (last : child 1 (advance u) hi v) (close : (token v).text = "]") :
      Selector logical child base s (.yield (.window base (token s).toSite lo hi)) (advance v)

abbrev Suffix (logical : Bool) (child : ExprRule) := Steps (Selector logical child)

theorem Lifts.selector {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Selector logical child base) (Selector logical other base) lo hi := by
  intro s x t h
  cases h with
  | stop end_ => exact .known .refl (.stop end_)
  | mark op => exact .known .advance (.mark op)
  | field dot name pick =>
    exact (((Applications.selection_lifts f pick).before .advance).lead).map (.field dot name ·)
  | whole bracket dots => exact .known ((Span.advance.trans .advance).trans .advance) (.whole bracket dots)
  | counted bracket dots written count close =>
    exact (((f count).before .advance).after .advance).lead.map fun n => .counted bracket dots written n close
  | tail bracket form a dots =>
    exact (((f a).after (Span.advance.trans .advance)).lead).map fun v => .tail bracket form v dots
  | interval bracket form a dots written b close =>
    exact (((f a).after .advance).seq ((f b).after .advance) fun a b => Selector.interval bracket form a dots written b close).lead
  | address bracket mark value close =>
    exact (((f value).before .advance).after .advance).lead.map fun v => .address bracket mark v close
  | index bracket form value close =>
    exact (((f value).after .advance).lead).map fun v => .index bracket form v close
  | window bracket form a dots b close =>
    exact ((((f a).after .advance).seq ((f b).after .advance) fun a b => Selector.window bracket form a dots b close).lead)

theorem Lifts.suffix {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Suffix logical child base) (Suffix logical other base) lo hi := by
  exact steps f.selector

private theorem loopSpec (logical : Bool) :
    ∃ pick : Expr → Parse (ForInStep Expr),
      (∀ base, Vive.Surface.Parser.postfix logical base = loop pick base) ∧
      (∀ base s e t, Reads (pick base) s e t ↔ Selector logical ReadExpr base s e t) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left 1
  · intro base
    rw [Vive.Surface.Parser.postfix]
    simp only [bind_pure, forIn_eq]
    exact rfl
  · intro base s e t
    simp only [accept_bind, ↓prefix_bind, reads_bind, reads_ite, reads_peek, reads_take, reads_discard, reads_identifier,
      Applications.selection_iff, reads_expect, reads_pure, pure_bind, and_assoc, exists_and_left, exists_eq_left']
    simp [and_assoc, exists_and_left]
    constructor
    · rintro (⟨dot, name, _, pick, rfl⟩ | ⟨noDot, rest⟩)
      · exact .field dot name pick
      rcases rest with ⟨bracket, whole | ⟨dots_, marked | ⟨plain, _, _, first, tail⟩⟩⟩ | ⟨end_, ⟨op,rfl,rfl⟩ | ⟨done_,rfl,rfl⟩⟩
      · rcases whole with ⟨dots,⟨stop,rfl,rfl⟩ | ⟨written,_,_,count,close,rfl,rfl⟩⟩
        · exact .whole bracket ⟨dots,stop⟩
        · exact .counted bracket dots written count close
      · obtain ⟨frame,mark,_,_,pos,close,rfl,rfl⟩ := marked
        exact .address bracket ⟨frame,mark⟩ pos close
      · have form : plainIndex logical (advance s) := ⟨dots_,plain⟩
        rcases tail with ⟨dots,⟨stop,rfl,rfl⟩ | ⟨written,_,_,last,close,rfl,rfl⟩⟩ | ⟨_,rest⟩
        · exact .tail bracket form first ⟨dots,stop⟩
        · exact .interval bracket form first dots written last close
        · rcases rest with ⟨_,close,rfl,rfl⟩ | ⟨sep,_,_,last,close,rfl,rfl⟩
          · exact .index bracket form first close
          · exact .window bracket form first sep last close
      · exact .mark op
      · exact .stop ⟨noDot,end_,done_⟩
    · intro h
      cases h with
      | mark op => simp [op]
      | stop stop => simp [stop.1,stop.2.1,stop.2.2]
      | field dot name pick => exact .inl ⟨dot, name, _, pick, rfl⟩
      | whole bracket dots =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inl ⟨dots.1,.inl ⟨dots.2,rfl,rfl⟩⟩⟩⟩
      | counted bracket dots written count close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inl ⟨dots,.inr ⟨written,_,_,count,close,rfl,rfl⟩⟩⟩⟩
      | address bracket mark value close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inr ⟨by simp [leadingDots,mark.2],
          .inl ⟨mark.1,mark.2,_,_,value,close,rfl,rfl⟩⟩⟩⟩
      | tail bracket form first dots =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inr ⟨form.1, .inr ⟨form.2, _, _, first,
          .inl ⟨dots.1,.inl ⟨dots.2,rfl,rfl⟩⟩⟩⟩⟩⟩
      | interval bracket form first dots written last close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inr ⟨form.1, .inr ⟨form.2, _, _, first,
          .inl ⟨dots,.inr ⟨written,_,_,last,close,rfl,rfl⟩⟩⟩⟩⟩⟩
      | index bracket form first close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inr ⟨form.1, .inr ⟨form.2, _, _, first,
          .inr ⟨by simp [leadingDots,close],.inl ⟨by cases logical <;> simp [close],close,rfl,rfl⟩⟩⟩⟩⟩⟩
      | window bracket form first sep last close =>
        exact .inr ⟨by simp [bracket], .inl ⟨bracket, .inr ⟨form.1, .inr ⟨form.2, _, _, first,
          .inr ⟨by cases logical <;> simp [leadingDots,sep],.inr ⟨sep,_,_,last,close,rfl,rfl⟩⟩⟩⟩⟩⟩

theorem postfix_iff : Reads (Vive.Surface.Parser.postfix logical base) s x t ↔ Suffix logical ReadExpr base s x t := by
  obtain ⟨pick,eq,hp⟩ := loopSpec logical
  rw [eq,loop_iff,Steps.congr hp]

end ViveProofs.Parser
