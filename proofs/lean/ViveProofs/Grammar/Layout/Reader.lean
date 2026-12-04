-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Rules

/-! Materialize EBNF layout markers at line boundaries of a located token
    stream. Stack entries are the columns at which live blocks began. -/

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

private def pop {p : Nat × List Nat → Prop} (column : Nat) (levels : List Nat) (count : Nat)
    (finish : ∀ k rest, Dedents column levels k rest → p (count+k,rest)) : Option {x // p x} :=
  match levels with
  | [] => none
  | n :: rest =>
    if eq : column = n then some ⟨(count,n :: rest),finish 0 _ (by cases eq; exact .here)⟩
    else if lower : column < n then
      pop column rest (count+1) (fun k out h => by
        rw [Nat.add_right_comm,Nat.add_assoc]
        exact finish _ _ (.pop lower h))
    else none

private def unwind (column : Nat) (levels : List Nat) :
    Option {p : Nat × List Nat // Dedents column levels p.1 p.2} :=
  pop column levels 0 (fun k rest h => by simpa using h)

private def shift (t : Token) (levels : List Nat) :
    Except String {p : List Token × List Nat // Shift t levels p.1 p.2} := do
  match levels with
  | [] => throw "missing initial layout column"
  | n :: rest =>
    if deeper : n < t.column then
      return ⟨([indent t], t.column :: n :: rest), .deeper deeper⟩
    let some d := unwind t.column (n :: rest)
      | throw s!"inconsistent indentation at line {t.line}, column {t.column}"
    return ⟨(List.replicate d.val.1 (dedent t), d.val.2), .align d.property⟩

private def plain (t : Token) : Except String (PLift (marker t = false)) :=
  if ok : marker t = false then .ok ⟨ok⟩ else .error s!"unexpected layout marker at line {t.line}"

private theorem prepend (xs rev tail : List Token) :
    (xs.reverseAux rev).reverseAux tail = rev.reverseAux (xs ++ tail) := by
  simp [List.reverseAux_eq,List.append_assoc]

/-- The prefix is stored in reverse order. The proof that it extends
any valid suffix is erased, so every recursive call is a tail call. -/
private def rows {p : List Token → Prop} (prev : Token) (levels : List Nat) (table : Bool) (xs rev : List Token)
    (finish : ∀ ys, Rows prev levels table xs ys → p (rev.reverseAux ys)) : Except String {ys // p ys} := do
  match xs with
  | [] => return ⟨rev.reverseAux (newline prev :: List.replicate (levels.length - 1) (dedent prev)),finish _ .done⟩
  | t :: rest =>
    let ok ← plain t
    if same : prev.line = t.line then
      rows t levels (within table t) rest (t :: rev) (fun _ h => finish _ (.same ok.down same h))
    else if later : prev.line < t.line then
      if inside : table = true then
        rows t levels (within table t) rest (t :: (boundary prev t).reverseAux rev) (fun _ h => by
          rw [List.reverseAux,prepend]
          exact finish _ (.continued ok.down later inside h))
      else
        let s ← shift t levels
        rows t s.val.2 (tableStart t rest) rest (t :: s.val.1.reverseAux (newline prev :: rev)) (fun ys h => by
          rw [List.reverseAux,prepend]
          exact finish _ (.next ok.down later (Bool.eq_false_iff.mpr inside) s.property h))
    else throw s!"out-of-order token at line {t.line}"

/-- Insert the markers justified by the located tokens of a logical module.
    The caller passes the production lexer stream up to its end marker. -/
def read (raw : List Token) : Except String {ts // Valid raw ts} := do
  match raw with
  | [] => return ⟨[], .empty⟩
  | t :: rest =>
    let ok ← plain t
    let s ← shift t [1]
    rows t s.val.2 (tableStart t rest) rest (t :: s.val.1.reverseAux []) (fun ys h => by
      rw [List.reverseAux,prepend]
      exact .start ok.down s.property h)

private theorem pop_complete {p : Nat × List Nat → Prop} (h : Dedents col levels k next) (count : Nat)
    (finish : ∀ n rest, Dedents col levels n rest → p (count+n,rest)) :
    pop col levels count finish = some ⟨(count+k,next),finish _ _ h⟩ := by
  induction h generalizing count with
  | here => simp [pop]
  | pop lower d ih => simp [pop,Nat.ne_of_lt lower,lower,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem unwind_complete (h : Dedents col levels k next) :
    unwind col levels = some ⟨(k,next),h⟩ := by
  simp [unwind,pop_complete h]

private theorem shift_complete (h : Shift t levels marks next) :
    shift t levels = .ok ⟨(marks, next), h⟩ := by
  cases h with
  | deeper lower => simp [shift, lower, pure, Except.pure]
  | align d =>
    have popped := unwind_complete d
    cases d with
    | here => simp [shift, popped, bind, Except.bind, pure, Except.pure]
    | pop lower _ => simp [shift, Nat.not_lt.mpr (Nat.le_of_lt lower), popped, bind, Except.bind, pure, Except.pure]

private theorem rows_complete {p : List Token → Prop} (h : Rows prev levels table ts ys) (rev : List Token)
    (finish : ∀ tail, Rows prev levels table ts tail → p (rev.reverseAux tail)) :
    rows prev levels table ts rev finish = .ok ⟨rev.reverseAux ys,finish _ h⟩ := by
  induction h generalizing rev with
  | done => rfl
  | same ok eq _ ih => simp [rows,plain,ok,eq,ih,bind,Except.bind,List.reverseAux]
  | continued ok later inside _ ih =>
    cases inside
    simp [rows,plain,ok,later,Nat.ne_of_lt later,ih,bind,Except.bind,List.reverseAux,prepend]
  | next ok later outside step _ ih =>
    simp [rows,plain,ok,later,outside,Nat.ne_of_lt later,shift_complete step,ih,bind,Except.bind,List.reverseAux,prepend]

/-- Every valid insertion of layout markers is exactly the stream
    returned by the reader. -/
theorem read_complete (h : Valid raw ts) : read raw = .ok ⟨ts, h⟩ := by
  cases h with
  | empty => rfl
  | start ok step after =>
    simp [read, plain, ok, shift_complete step, rows_complete after, bind, Except.bind, List.reverseAux, prepend]

theorem read_iff : (read raw).map Subtype.val = .ok ts ↔ Valid raw ts := by
  constructor
  · cases found : read raw with
    | error e => intro h; cases h
    | ok got => intro h; cases Except.ok.inj h; exact got.property
  · intro h; rw [read_complete h]; rfl

end ViveProofs.Grammar.Layout
