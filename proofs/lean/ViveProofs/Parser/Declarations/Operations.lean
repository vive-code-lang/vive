-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Balance
import ViveProofs.Parser.Path

/-! The value parser delimits an operation for its subsequent role
reader. The result retains the exact slice from the original array.
These judgments describe that boundary and both continuation extents. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor FunctionDecl)
open Vive.Surface.Parser (skipBalanced continuations operationTail lexicalTail)

def Group (l r : String) (s t : Cursor) :=
  (token s).text = l ∧ ∃ n, Extent l r s n ∧ {s with pos := n} = t

theorem group_iff {a : Unit} : Reads (skipBalanced l r) s a t ↔ Group l r s t := skipBalanced_iff

theorem Group.span (h : Group l r s t) : Span s t := by
  obtain ⟨_,_,bound,rfl⟩ := h
  exact ⟨rfl,Nat.le_of_lt bound.bounds.1⟩

inductive Branches (s : Cursor) : Cursor → Prop
  | failure (alt : (token s).text = "else") (block_ : Group "{" "}" (advance s) t) : Branches s t
  | success (block_ : Group "{" "}" s t) (no : (token t).text ≠ "else") : Branches s t
  | both (first : Group "{" "}" s u) (alt : (token u).text = "else") (second : Group "{" "}" (advance u) t) :
      Branches s t

def finishAt (s : Cursor) := if (token s).text == ";" then advance s else s

theorem finishAt_span : Span s (finishAt s) := by unfold finishAt; split <;> first | exact .advance | exact .refl

private theorem end_iff {a : Unit} : Reads (discard <| Vive.Surface.accept ";") s a t ↔ finishAt s = t := by
  by_cases yes : (token s).text = ";" <;> simp [finishAt,yes]

def Retained (start : Nat) (s : Cursor) (f : FunctionDecl) (t : Cursor) : Prop :=
  (∃ u, Branches s u ∧ finishAt u = t) ∧ f = {body := .operation (t.tokens.extract start t.pos)}

private theorem branches_iff {x : Unit} : Reads continuations s x t ↔ Branches s t := by
  cases x
  simp [continuations,group_iff,reads_ite,and_assoc,exists_and_left]
  constructor
  · rintro (⟨alt,(⟨no,_⟩ | ⟨_,body⟩)⟩ | ⟨_,u,first,(⟨no,rfl⟩ | ⟨alt,second⟩)⟩)
    · contradiction
    · exact .failure alt body
    · exact .success first no
    · exact .both first alt second
  · intro b
    cases b with
    | failure alt body => exact .inl ⟨alt,.inr ⟨alt,body⟩⟩
    | success body no => exact .inr ⟨by simp [body.1],_,body,.inl ⟨no,rfl⟩⟩
    | both first alt second => exact .inr ⟨by simp [first.1],_,first,.inr ⟨alt,second⟩⟩

theorem retained_iff : Reads (operationTail start) s f t ↔ Retained start s f t := by
  unfold operationTail
  simp only [reads_bind,branches_iff,end_iff,reads_get,reads_pure,and_assoc,exists_and_left,exists_eq_left']
  simp [Retained]
  constructor
  · rintro ⟨u,b,rfl,rfl⟩; exact ⟨⟨u,b,rfl⟩,rfl⟩
  · rintro ⟨⟨u,b,rfl⟩,rfl⟩; exact ⟨u,b,rfl,rfl⟩

theorem Branches.span (b : Branches s t) : Span s t := by
  cases b with
  | failure _ b => exact Span.advance.trans b.span
  | success b => exact b.span
  | both a _ b => exact (a.span.trans .advance).trans b.span

theorem Retained.span (h : Retained start s f t) : Span s t := by
  obtain ⟨⟨_,b,rfl⟩,_⟩ := h
  exact b.span.trans finishAt_span

inductive LexicalTail (start : Nat) (s : Cursor) : FunctionDecl → Cursor → Prop
  | body (roles : Group "(" ")" s u) (eq : (token u).text = "=")
      (target : Path (advance u) n v) (args : Group "(" ")" v w) (rest : Retained start w f t) :
      LexicalTail start s f t

theorem lexicalTail_iff : Reads (lexicalTail start) s f t ↔ LexicalTail start s f t := by
  simp [lexicalTail,group_iff,reference_iff,retained_iff,and_assoc,exists_and_left]
  constructor
  · rintro ⟨u,roles,eq,v,⟨n,target⟩,w,args,rest⟩
    exact .body roles eq target args rest
  · rintro ⟨roles,eq,target,args,rest⟩
    exact ⟨_,roles,eq,_,⟨_,target⟩,_,args,rest⟩

theorem LexicalTail.span (h : LexicalTail start s f t) : Span s t := by
  obtain ⟨roles,_,target,args,rest⟩ := h
  exact (((roles.span.trans .advance).trans target.span.1).trans args.span).trans rest.span

theorem LexicalTail.tokens (h : LexicalTail start s f t) :
    f = {body := .operation (t.tokens.extract start t.pos)} := by
  obtain ⟨_,_,_,_,rest⟩ := h
  exact rest.2

end ViveProofs.Parser.Declarations
