-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Primary

/-! Composition across C binary precedence levels. The suffix
    may include a weaker operator belonging to a caller. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Expr)
open Vive.C.Scalar.Parser (infix? suffix Scope)

private theorem higher (ok : Stop p ts) (above : p ≤ q) : Stop q ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | name | number | unsignedInt | unsigned => rfl
    | symbol op =>
      cases query : (op == "?") <;> cases got : infix? op <;> simp [Stop,query,got] at ok ⊢ <;> omega

/-- At binding powers through this threshold, the given expression
    finishes before any weaker or equal operator. Its reader can
    continue from that precise operand with sufficient fuel. -/
structure Infix (high : Nat) (ts : Tokens) (x : Expr) (scope : Scope := {}) : Prop where
  nonempty : ts ≠ []
  start : NoCast ts
  reduce : ∀ {p n tail}, p ≤ high → 2*ts.length < n → NoPostfix tail → Stop (high+1) tail →
    ∃ k, n ≤ k + 2*ts.length ∧ Vive.C.Scalar.Parser.read (.count n) scope p (ts ++ tail) = suffix (.count k) scope p x tail

variable {scope : Scope}

theorem Primary.power (head_ : Primary ts x scope) (p : Nat) : Infix p ts x scope := by
  refine ⟨head_.nonempty,head_.notCast,?_⟩
  intro _ n tail _ fuel bound _
  have pos := List.length_pos_iff.mpr head_.nonempty
  cases n with
  | zero => omega
  | succ n => exact ⟨n,by omega,read_head (head_.take (by omega) bound)⟩

theorem Infix.read (h : Infix high ts x scope) (threshold : p ≤ high) (fuel : 2*ts.length < n)
    (after : NoPostfix tail) (end_ : Stop p tail) :
    Vive.C.Scalar.Parser.read (.count n) scope p (ts ++ tail) = some (x,tail) := by
  obtain ⟨k,room,parse⟩ := h.reduce threshold fuel after (higher end_ (by omega))
  cases k with
  | zero => omega
  | succ k => exact parse.trans (suffixed end_)

theorem Infix.group (h : Infix high ts x scope) (power : 1 ≤ high) : Primary (.symbol "(" :: ts ++ [.symbol ")"]) x scope :=
  Receives.primary (inside h.nonempty h.start (fun n => h.read power n (closing _) rfl)) (by simp) (nonType _)

private theorem ordinary (ok : infix? symbol_ = some rule) :
    symbol_ ≠ "?" ∧ NoPostfix (.symbol symbol_ :: tail) := by
  simp [NoPostfix,Standalone,Closed]
  repeat' first | constructor | (rintro rfl; contradiction)

theorem Infix.binary (left : Infix pl xs x scope) (right : Infix pr ys y scope)
    (rule : infix? op = some (power,f)) (lhs : power ≤ pl) (rhs : power < pr) :
    Infix power (xs ++ .symbol op :: ys) (f x y) scope := by
  refine ⟨by simp,left.start.append left.nonempty,?_⟩
  intro p n tail allowed fuel bound stop
  let rest := ys ++ tail
  obtain ⟨regular,pos⟩ := ordinary (tail := rest) rule
  have low : Stop (pl+1) (.symbol op :: rest) := by simp [Stop,rule,regular]; omega
  simp only [List.length_append,List.length_cons] at fuel
  obtain ⟨k,next,parse⟩ := left.reduce (p := p) (n := n) (by omega) (by omega) pos low
  cases k with
  | zero => omega
  | succ k =>
    have after := right.read (n := k) (by omega) (by omega) bound stop
    refine ⟨k,by simp; omega,?_⟩
    rw [List.append_assoc,List.cons_append]
    exact parse.trans (infixed rule regular allowed after)

theorem Infix.choose (test : Infix pc ts c scope) (first : Infix px xs x scope) (second : Infix py ys y scope)
    (c_ : 1 ≤ pc) (x_ : 1 ≤ px) (y_ : 1 ≤ py) :
    Nested (ts ++ .symbol "?" :: xs ++ .symbol ":" :: ys) (.cond c x y) scope := by
  intro n trailing room
  let alt := ys ++ .symbol ")" :: trailing
  let arms := xs ++ .symbol ":" :: alt
  have no : NoPostfix (.symbol "?" :: arms) := by simp [NoPostfix,Standalone,Closed]
  have stop : Stop (pc+1) (.symbol "?" :: arms) := by
    simp [Stop,show infix? "?" = none from rfl]; omega
  simp only [List.length_append,List.length_cons] at room
  obtain ⟨k,budget,done⟩ := test.reduce (p := 1) (n := n) c_ (by omega) no stop
  cases k with
  | zero => omega
  | succ k =>
    have yval := second.read (n := k) y_ (by omega) (closing trailing) rfl
    have tail : NoPostfix (.symbol ":" :: alt) := by simp [NoPostfix,Standalone,Closed]
    have xval := first.read (n := k) x_ (by omega) tail rfl
    simp only [List.append_assoc,List.cons_append]
    exact done.trans (conditional xval yval)

end ViveProofs.Renderer.Operands
