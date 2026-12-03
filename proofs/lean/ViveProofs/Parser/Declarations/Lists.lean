-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Syntax

/-! Nonempty comma lists and possibly empty parenthesized lists.
The comma commits the reader to another item. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Cursor Parse accept)
open Vive.Surface.Parser (commaList parens)
open scoped Vive.Surface.Pass.Recursion

variable {α : Type} {r : Cursor → α → Cursor → Prop}

inductive Commas (r : Cursor → α → Cursor → Prop) : Cursor → List α → Cursor → Prop
  | stop (end_ : (token s).text ≠ ",") : Commas r s [] s
  | more (comma : (token s).text = ",") (head : r (advance s) x u) (rest : Commas r u xs t) :
      Commas r s (x :: xs) t

inductive Separated (r : Cursor → α → Cursor → Prop) : Cursor → List α → Cursor → Prop
  | first (head : r s x u) (rest : Commas r u xs t) : Separated r s (x :: xs) t

inductive Parens (r : Cursor → α → Cursor → Prop) : Cursor → List α → Cursor → Prop
  | empty (op : (token s).text = "(") (cl : (token (advance s)).text = ")") :
      Parens r s [] (advance (advance s))
  | items (op : (token s).text = "(") (start : (token (advance s)).text ≠ ")")
      (body : Separated r (advance s) xs t) (cl : (token t).text = ")") :
      Parens r s xs (advance t)

private def step (p : Parse α) (xs : Array α) : Parse (ForInStep (Array α)) := do
  if ← accept "," then return .yield (xs.push (← p)) else return .done xs

@[local simp] private theorem step_done : Reads (step p xs) s (.done ys) t ↔
    (token s).text ≠ "," ∧ xs = ys ∧ s = t := by simp [step, and_assoc, and_left_comm, and_comm]

@[local simp] private theorem step_yield : Reads (step p xs) s (.yield ys) t ↔
    (token s).text = "," ∧ ∃ a, Reads p (advance s) a t ∧ xs.push a = ys := by
  simp [step, and_assoc, exists_and_left]

private theorem commas_of_steps (h : Steps (fun b => Reads (step p b)) xs s ys t) :
    ∃ tail, Commas (Reads p) s tail t ∧ ys.toList = xs.toList ++ tail := by
  induction h with
  | done stop =>
    obtain ⟨end_,rfl,rfl⟩ := step_done.mp stop
    exact ⟨[],.stop end_,by simp⟩
  | more next _ ih =>
    obtain ⟨comma,a,head,rfl⟩ := step_yield.mp next
    obtain ⟨tail,rest,items⟩ := ih
    exact ⟨a :: tail,.more comma head rest,by simpa using items⟩

private theorem Commas.steps (h : Commas (Reads p) s tail t)
    (items : ys.toList = xs.toList ++ tail) :
    Steps (fun b => Reads (step p b)) xs s ys t := by
  induction h generalizing xs with
  | stop end_ =>
    have e : ys = xs := by simpa using items
    exact .done (step_done.mpr ⟨end_,e.symm,rfl⟩)
  | more comma head _ ih =>
    exact .more (step_yield.mpr ⟨comma,_,head,rfl⟩) (ih (by simpa using items))

theorem commaList_iff : Reads (commaList p) s xs t ↔ Separated (Reads p) s xs.toList t := by
  change Reads (p >>= fun a => forIn Lean.Loop.mk #[a] (fun _ => step p) >>= pure) s xs t ↔ _
  simp only [bind_pure, reads_bind, forIn_iff]
  constructor
  · rintro ⟨a,u,head,steps⟩
    obtain ⟨tail,rest,items⟩ := commas_of_steps steps
    rw [items]
    exact .first head rest
  · intro h
    generalize items : xs.toList = ys at h
    cases h with
    | first head rest => exact ⟨_,_,head,rest.steps items⟩

theorem parens_iff : Reads (parens p) s xs t ↔ Parens (Reads p) s xs.toList t := by
  simp [parens, commaList_iff, and_assoc, exists_and_left]
  constructor
  · rintro ⟨op,(⟨start,ys,u,items,cl,rfl,rfl⟩ | ⟨cl,rfl,rfl⟩)⟩
    · exact .items op start items cl
    · exact .empty op cl
  · intro h
    generalize items : xs.toList = ys at h
    cases h with
    | empty op cl => exact ⟨op,.inr ⟨cl,by simpa using items.symm,rfl⟩⟩
    | items op start body cl => exact ⟨op,.inl ⟨start,xs,_,items ▸ body,cl,rfl,rfl⟩⟩

theorem Commas.map (h : Commas r s xs t) (f : ∀ s a t, r s a t → q s a t) :
    Commas q s xs t := by
  induction h with
  | stop end_ => exact .stop end_
  | more comma first _ ih => exact .more comma (f _ _ _ first) ih

theorem Separated.map (h : Separated r s xs t) (f : ∀ s a t, r s a t → q s a t) :
    Separated q s xs t := by
  cases h with
  | first head tail => exact .first (f _ _ _ head) (tail.map f)

theorem Parens.map (h : Parens r s xs t) (f : ∀ s a t, r s a t → q s a t) :
    Parens q s xs t := by
  cases h with
  | empty op cl => exact .empty op cl
  | items op start body cl => exact .items op start (body.map f) cl

def Advancing (r : Cursor → α → Cursor → Prop) : Prop :=
  ∀ {s a t}, r s a t → Span s t

theorem Commas.span (h : Commas r s xs t) (move : Advancing r) : Span s t := by
  induction h with
  | stop => exact .refl
  | more _ head _ ih => exact (Span.advance.trans (move head)).trans ih

theorem Separated.span (h : Separated r s xs t) (move : Advancing r) : Span s t := by
  cases h with
  | first head tail => exact (move head).trans (tail.span move)

theorem Parens.span (h : Parens r s xs t) (move : Advancing r) : Span s t := by
  cases h with
  | empty => exact Span.advance.trans .advance
  | items _ _ body => exact (Span.advance.trans (body.span move)).trans .advance

theorem Commas.mapWithin (h : Commas r s xs t) (start : Span base s) (move : Advancing r)
    (f : ∀ u a v, Span base u → r u a v → q u a v) : Commas q s xs t := by
  induction h with
  | stop end_ => exact .stop end_
  | more comma head _ ih =>
    have here := start.trans .advance
    exact .more comma (f _ _ _ here head) (ih (here.trans (move head)))

theorem Parens.mapWithin (h : Parens r s xs t) (move : Advancing r)
    (f : ∀ u a v, Span s u → r u a v → q u a v) : Parens q s xs t := by
  cases h with
  | empty op cl => exact .empty op cl
  | items op start body cl =>
    cases body with
    | first head tail =>
      exact .items op start (.first (f _ _ _ .advance head) (tail.mapWithin (Span.advance.trans (move head)) move f)) cl

open Grammar (Rule Rules)
open Grammar.Rule (literal many optional)
local infixr:60 " ⋅ " => Rule.seq

def itemsShape (item : Rule) := item ⋅ many (literal "," ⋅ item)

def parensShape (item : Rule) := literal "(" ⋅ optional (itemsShape item) ⋅ literal ")"

def Expresses (r : Cursor → α → Cursor → Prop) (g : Rules) (shape : Rule) : Prop :=
  ∀ {s a t}, r s a t → PlainNames s → Syntax g shape s t

theorem Commas.syntax (h : Commas r s xs t) (move : Advancing r)
    (ok : Expresses r g b) (plain : PlainNames s) :
    Syntax g (many (literal "," ⋅ b)) s t := by
  induction h with
  | stop => exact .none
  | more comma head _ ih =>
    exact ((Syntax.literal comma).seq (ok head plain.advance)).more (ih (plain.advance.span (move head)))

theorem Separated.syntax (h : Separated r s xs t) (move : Advancing r)
    (ok : Expresses r g b) (plain : PlainNames s) :
    Syntax g (itemsShape b) s t := by
  cases h with
  | first head tail => exact (ok head plain).seq (tail.syntax move ok (plain.span (move head)))

theorem Parens.syntax (h : Parens r s xs t) (move : Advancing r)
    (ok : Expresses r g b) (plain : PlainNames s) :
    Syntax g (parensShape b) s t := by
  cases h with
  | empty op cl => exact (Syntax.literal op).seq (Syntax.absent.seq (Syntax.literal cl))
  | items op _ body cl =>
    exact (Syntax.literal op).seq ((body.syntax move ok plain.advance).present.seq (Syntax.literal cl))

end ViveProofs.Parser.Declarations
