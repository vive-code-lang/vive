-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Call

/-! A scalar input followed by => and a destination forms one
    operand. Both source and destination precede the rest of the
    cut, and the destination occupies no parameter position. -/
namespace ViveProofs.CoreSyntax.Call.Forwarding
open Vive.Source.Call (resultArguments select)

abbrev Input := String × Option String

inductive Groups : List String → List Input → Prop where
  | nil : Groups [] []
  | copy (src : a ≠ "=>") (dst : b ≠ "=>") (rest : Groups words xs) :
      Groups (a::"=>"::b::words) ((a,some b)::xs)
  | pass (src : a ≠ "=>") (end_ : words.head? ≠ some "=>") (rest : Groups words xs) :
      Groups (a::words) ((a,none)::xs)

private theorem copy_ (a : x ≠ "=>") (b : y ≠ "=>") :
    resultArguments (x::"=>"::y::ws) = (do return (x,some y) :: (← resultArguments ws)) := by
  simp [resultArguments,a,b]

private theorem pass_ (a : x ≠ "=>") (b : ws.head? ≠ some "=>") :
    resultArguments (x::ws) = (do return (x,none) :: (← resultArguments ws)) := by
  cases ws with
  | nil => simp [resultArguments,a]
  | cons y ys =>
    have no : y ≠ "=>" := by simpa using b
    rw [resultArguments] <;> simp [a,no]

private theorem push {r : Except String (List Input)} :
    (do return x :: (← r)) = .ok ys ↔ ∃ xs, r = .ok xs ∧ ys = x :: xs := by
  cases r <;> simp [pure,Except.pure,bind,Except.bind,eq_comm]

theorem groups_iff : resultArguments words = .ok xs ↔ Groups words xs := by
  constructor
  · intro h
    induction words using Vive.Source.Call.resultArguments.induct generalizing xs with
    | case1 => cases h; exact .nil
    | case2 => simp [resultArguments] at h
    | case3 x no => simp [resultArguments,no] at h
    | case4 x y ws no yes _ => simp [resultArguments,no,yes] at h; cases h
    | case5 x y ws no dst ih =>
      have not_ : y ≠ "=>" := by simpa using dst
      rw [copy_ no not_,push] at h
      obtain ⟨_,ok,rfl⟩ := h
      exact .copy no not_ (ih ok)
    | case6 x ws no short long ih =>
      have end_ : ws.head? ≠ some "=>" := by
        cases ws with
        | nil => simp
        | cons y ys =>
          simp only [List.head?_cons,Option.some.injEq,ne_eq]
          intro eq
          subst y
          cases ys with
          | nil => exact short rfl
          | cons _ _ => exact long _ _ rfl
      rw [pass_ no end_,push] at h
      obtain ⟨_,ok,rfl⟩ := h
      exact .pass no end_ (ih ok)
  · intro g
    induction g with
    | nil => rfl
    | copy a b _ ih => rw [copy_ a b,push]; exact ⟨_,ih,rfl⟩
    | pass a b _ ih => rw [pass_ a b,push]; exact ⟨_,ih,rfl⟩

def bare (s : String) : Input := (s,none)

theorem plain (no : "=>" ∉ words) : Groups words (words.map bare) := by
  induction words with
  | nil => exact .nil
  | cons w ws ih =>
    have rest : "=>" ∉ ws := fun m => no (List.mem_cons_of_mem _ m)
    exact .pass (fun e => no (by simp [e])) (by cases ws <;> simp_all [eq_comm]) (ih rest)

def grant (g : Input) := g.2.isNone && g.1.startsWith "@"
def chosen (xs : List Input) := (select (bare "with") (bare "-") grant xs).1

def offered (xs : List Input) := (select (bare "with") (bare "-") grant xs).2

def bundle (gs : List Input) : Vive.Source.Call :=
  ⟨(chosen gs).map (List.map Prod.fst), (offered gs).map Prod.fst⟩

def Binding (words : List String) (call_ : Vive.Source.Call) :=
  ∃ xs, Groups words xs ∧ call_ = bundle xs

end ViveProofs.CoreSyntax.Call.Forwarding
