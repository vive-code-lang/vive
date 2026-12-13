-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Arguments
import ViveProofs.Parser.Path
import ViveProofs.Parser.Region

/-! Field selectors, indices, windows and propagation compose from left to right. -/
namespace ViveProofs.Parser

open Vive.Surface
open Pass.Recursion (loop)
open scoped Pass.Recursion

def leadingDots (logical : Bool) (s : Cursor) :=
  logical && ((token s).text == ".." || (token s).text == "..=")

theorem prefix_bind (next : Option Token → Parse α) :
    Reads (Vive.Surface.Parser.windowPrefix? logical >>= next) s x t ↔
      (leadingDots logical s ∧ Reads (next (some (token s))) (advance s) x t) ∨
      (leadingDots logical s = false ∧ Reads (next none) s x t) := by
  unfold Vive.Surface.Parser.windowPrefix?
  simp only [reads_bind,reads_ite,reads_take,reads_pure,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  simp only [show (logical && ((token s).text == ".." || (token s).text == "..=")) = leadingDots logical s from rfl]
  cases leadingDots logical s <;> simp [and_assoc,exists_and_left]

def whole (logical : Bool) (s : Cursor) :=
  logical = true ∧ (token s).text = ".." ∧ (token (advance s)).text = "]"

def plainIndex (logical : Bool) (s : Cursor) :=
  leadingDots logical s = false ∧ (logical = true → (token s).text ≠ "@")

def endpoint (s : Cursor) (first last : Expr) :=
  Subscript.window first (.windowExtent (token s) first last)

/-- Shared by postfix selectors and call operands, including the closing bracket. -/
inductive Bracket (logical : Bool) (child : ExprRule) (s : Cursor) : Subscript → Cursor → Prop
  | whole (dots : whole logical s) :
      Bracket logical child s (endpoint s (.literal (token s) 0) (.name (token s))) (advance (advance s))
  | counted (dots : leadingDots logical s) (written : (token (advance s)).text ≠ "]")
      (count : child 1 (advance s) n u) (close : (token u).text = "]") :
      Bracket logical child s (endpoint s (.literal (token s) 0) n) (advance u)
  | tail (explicit : plainIndex logical s) (first : child 1 s lo u) (dots : whole logical u) :
      Bracket logical child s (endpoint u lo (.name (token u))) (advance (advance u))
  | interval (explicit : plainIndex logical s) (first : child 1 s lo u)
      (dots : leadingDots logical u) (written : (token (advance u)).text ≠ "]")
      (last : child 1 (advance u) hi v) (close : (token v).text = "]") :
      Bracket logical child s (endpoint u lo hi) (advance v)
  | address (mark : logical = true ∧ (token s).text = "@")
      (value : child 1 (advance s) ix u) (close : (token u).text = "]") :
      Bracket logical child s (.index (.unary (token s) ix)) (advance u)
  | index (explicit : plainIndex logical s)
      (value : child 1 s ix u) (close : (token u).text = "]") :
      Bracket logical child s (.index ix) (advance u)
  | window (explicit : plainIndex logical s)
      (first : child 1 s lo u) (sep : (token u).text = if logical then "," else "..")
      (last : child 1 (advance u) hi v) (close : (token v).text = "]") :
      Bracket logical child s (.window lo hi) (advance v)

theorem Lifts.bracket {child other : ExprRule} (f : Lifts (child 1) (other 1) lo hi) :
    Lifts (Bracket logical child) (Bracket logical other) lo hi := by
  intro s x t h
  cases h with
  | whole dots => exact .known (Span.advance.trans .advance) (.whole dots)
  | counted dots written count close =>
    exact (((f count).before .advance).after .advance).map fun n => .counted dots written n close
  | tail form a dots => exact ((f a).after (Span.advance.trans .advance)).map fun v => .tail form v dots
  | interval form a dots written b close =>
    exact ((f a).after .advance).seq ((f b).after .advance) fun a b => .interval form a dots written b close
  | address mark value close =>
    exact (((f value).before .advance).after .advance).map fun v => .address mark v close
  | index form value close => exact ((f value).after .advance).map fun v => .index form v close
  | window form a dots b close =>
    exact ((f a).after .advance).seq ((f b).after .advance) fun a b => .window form a dots b close

theorem bracket_iff :
    Reads (Vive.Surface.Parser.subscript logical expression <* expect "]") s x t ↔
      Bracket logical ReadExpr s x t := by
  unfold Vive.Surface.Parser.subscript
  simp only [seqLeft_eq_bind,accept_bind, ↓prefix_bind, reads_bind, reads_ite, reads_peek, reads_take,
    reads_expect, reads_pure, reads_syntaxError, pure_bind,and_assoc,exists_and_left,exists_eq_left']
  simp [and_assoc,exists_and_left]

  constructor
  · rintro ⟨_,_,parts,close,rfl,rfl⟩
    rcases parts with ⟨dots,all_ | stop⟩ | ⟨plain,marked | ⟨noMark,_,_,first,tail⟩⟩
    · obtain ⟨last,open_,rfl,rfl⟩ := all_
      exact .whole ⟨(Bool.and_eq_true_iff.mp dots).1,open_,last⟩
    · obtain ⟨written,_,count,rfl⟩ := stop
      exact .counted dots written count close
    · obtain ⟨yes,mark,_,pos,rfl⟩ := marked
      exact .address ⟨yes,mark⟩ pos close
    have form : plainIndex logical s := ⟨plain,noMark⟩
    rcases tail with ⟨dots,all_ | stop⟩ | ⟨_,index | counted⟩
    · obtain ⟨last,open_,rfl,rfl⟩ := all_
      exact .tail form first ⟨(Bool.and_eq_true_iff.mp dots).1,open_,last⟩
    · obtain ⟨written,_,last,rfl⟩ := stop
      exact .interval form first dots written last close
    · obtain ⟨_,rfl,rfl⟩ := index
      exact .index form first close
    · obtain ⟨sep,_,count,rfl⟩ := counted
      exact .window form first sep count close
  · intro h
    cases h with
    | whole hit =>
      obtain ⟨rfl,dots,close⟩ := hit
      exact ⟨_,_,.inl ⟨by simp [leadingDots,dots],.inl ⟨close,dots,rfl,rfl⟩⟩,close,rfl,rfl⟩
    | counted dots written count close =>
      exact ⟨_,_,.inl ⟨dots,.inr ⟨written,_,count,rfl⟩⟩,close,rfl,rfl⟩
    | address mark pos close =>
      exact ⟨_,_,.inr ⟨by simp [leadingDots,mark.2],.inl ⟨mark.1,mark.2,_,pos,rfl⟩⟩,close,rfl,rfl⟩
    | tail form first hit =>
      obtain ⟨rfl,dots,close⟩ := hit
      exact ⟨_,_,.inr ⟨form.1,.inr ⟨form.2,_,_,first,
        .inl ⟨by simp [leadingDots,dots],.inl ⟨close,dots,rfl,rfl⟩⟩⟩⟩,close,rfl,rfl⟩
    | interval form first dots written last close =>
      exact ⟨_,_,.inr ⟨form.1,.inr ⟨form.2,_,_,first,
        .inl ⟨dots,.inr ⟨written,_,last,rfl⟩⟩⟩⟩,close,rfl,rfl⟩
    | index form first close =>
      exact ⟨_,_,.inr ⟨form.1,.inr ⟨form.2,_,_,first,
        .inr ⟨by simp [leadingDots,close],.inl ⟨by cases logical <;> simp [close],rfl,rfl⟩⟩⟩⟩,close,rfl,rfl⟩
    | window form first sep count close =>
      exact ⟨_,_,.inr ⟨form.1,.inr ⟨form.2,_,_,first,
        .inr ⟨by cases logical <;> simp [leadingDots,sep],.inr ⟨sep,_,count,rfl⟩⟩⟩⟩,close,rfl,rfl⟩

/-- A single postfix operation retains the field name or the opening bracket. -/
inductive Selector (logical : Bool) (child : ExprRule) (base : Expr) (s : Cursor) : ForInStep Expr → Cursor → Prop
  | mark (op : (token s).text = "?") : Selector logical child base s (.yield (.propagate (token s) base)) (advance s)
  | stop (boundary : (token s).text ≠ "." ∧ (token s).text ≠ "[" ∧ (token s).text ≠ "?") :
      Selector logical child base s (.done base) s
  | field (dot : (token s).text = ".")
      (name : Named (advance s) (token (advance s)).text)
      (pick : Applications.Selection logical child base (token (advance s)) (advance (advance s)) e t) :
      Selector logical child base s (.yield e) t
  | bracket (left : (token s).text = "[") (part : Bracket logical child (advance s) sub t) :
      Selector logical child base s (.yield (sub.select base (token s).toSite)) t

abbrev Suffix (logical : Bool) (child : ExprRule) := Steps (Selector logical child)

theorem Lifts.selector {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Selector logical child base) (Selector logical other base) lo hi := by
  intro s x t h
  cases h with
  | stop end_ => exact .known .refl (.stop end_)
  | mark op => exact .known .advance (.mark op)
  | field dot name pick =>
    exact (((Applications.selection_lifts f pick).before .advance).lead).map (.field dot name ·)
  | bracket left part => exact (f.bracket part).lead.map (.bracket left ·)

theorem Lifts.suffix {child other : ExprRule} (f : Lifts (child 1) (other 1) (advance lo) hi) (base) :
    Lifts (Suffix logical child base) (Suffix logical other base) lo hi :=
  steps f.selector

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
    simp only [reads_bind,reads_ite,reads_peek,reads_take,reads_discard,reads_identifier,
      Applications.selection_iff,bracket_iff,reads_pure,pure_bind,and_assoc,exists_and_left,exists_eq_left']
    simp [and_assoc,exists_and_left]
    constructor
    · rintro (⟨dot,name,_,pick,rfl⟩ | ⟨noDot,rest⟩)
      · exact .field dot name pick
      rcases rest with ⟨bracket,_,part,rfl⟩ | ⟨end_,⟨op,rfl,rfl⟩ | ⟨done_,rfl,rfl⟩⟩
      · exact .bracket bracket part
      · exact .mark op
      · exact .stop ⟨noDot,end_,done_⟩
    · intro h
      cases h with
      | mark op => simp [op]
      | stop stop => simp [stop.1,stop.2.1,stop.2.2]
      | field dot name pick => exact .inl ⟨dot,name,_,pick,rfl⟩
      | bracket left part => exact .inr ⟨by simp [left],.inl ⟨left,_,part,rfl⟩⟩

theorem postfix_iff : Reads (Vive.Surface.Parser.postfix logical base) s x t ↔ Suffix logical ReadExpr base s x t := by
  obtain ⟨pick,eq,hp⟩ := loopSpec logical
  rw [eq,loop_iff,Steps.congr hp]

end ViveProofs.Parser
