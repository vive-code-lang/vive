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

private theorem pass_ (a : x ≠ "=>") (b : ws.head? ≠ some "=>") :
    resultArguments.read (x::ws) acc = resultArguments.read ws ((x,none)::acc) := by
  cases ws with
  | nil => simp [resultArguments.read,a]
  | cons y ys =>
    have no : y ≠ "=>" := by simpa using b
    rw [resultArguments.read] <;> simp [a,no]

private theorem read_iff : resultArguments.read words acc = .ok out ↔
    ∃ xs, Groups words xs ∧ out = acc.reverse ++ xs := by
  constructor
  · intro h
    induction words, acc using Vive.Source.Call.resultArguments.read.induct with
    | case1 acc => cases h; exact ⟨[],.nil,by simp⟩
    | case2 => simp [resultArguments.read] at h
    | case3 x acc no => simp [resultArguments.read,no] at h
    | case4 x y ws acc no yes => simp [resultArguments.read,no,yes] at h
    | case5 x y ws acc no dst ih =>
      have not_ : y ≠ "=>" := by simpa using dst
      simp [resultArguments.read,no,not_] at h
      obtain ⟨_,g,eq⟩ := ih h
      exact ⟨_,.copy no not_ g,by simpa using eq⟩
    | case6 x ws acc no short long ih =>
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
      rw [pass_ no end_] at h
      obtain ⟨_,g,eq⟩ := ih h
      exact ⟨_,.pass no end_ g,by simpa using eq⟩
  · rintro ⟨xs,g,rfl⟩
    induction g generalizing acc with
    | nil => simp [resultArguments.read]
    | copy a b _ ih => simp [resultArguments.read,a,b,ih]
    | pass a b _ ih => simp [pass_ a b,ih]

theorem groups_iff : resultArguments words = .ok xs ↔ Groups words xs := by
  simp [resultArguments,read_iff]

def bare (s : String) : Input := (s,none)

theorem plain (no : "=>" ∉ words) : Groups words (words.map bare) := by
  induction words with
  | nil => exact .nil
  | cons w ws ih =>
    have rest : "=>" ∉ ws := fun m => no (List.mem_cons_of_mem _ m)
    exact .pass (fun e => no (by simp [e])) (by cases ws <;> simp_all [eq_comm]) (ih rest)

def grant (g : Input) := g.2.isNone && g.1.startsWith "@"
def chosen (xs : List Input) := (select (bare "-") grant xs).1

def offered (xs : List Input) := (select (bare "-") grant xs).2

def bundle (gs : List Input) : Vive.Source.Call :=
  ⟨(chosen gs).map (List.map Prod.fst), (offered gs).map Prod.fst⟩

def Binding (words : List String) (call_ : Vive.Source.Call) :=
  ∃ xs, Groups words xs ∧ call_ = bundle xs

end ViveProofs.CoreSyntax.Call.Forwarding
