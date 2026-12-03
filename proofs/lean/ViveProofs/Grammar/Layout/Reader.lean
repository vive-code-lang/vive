-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Rules

/-! Materialize EBNF layout markers at line boundaries of a located token
    stream. Stack entries are the columns at which live blocks began. -/

namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

private def unwind (column : Nat) (levels : List Nat) :
    Option {p : Nat × List Nat // Dedents column levels p.1 p.2} :=
  match levels with
  | [] => none
  | n :: rest =>
    if eq : column = n then some ⟨(0, n :: rest), by cases eq; exact .here⟩
    else if lower : column < n then do
      let d ← unwind column rest
      return ⟨(d.val.1 + 1, d.val.2), .pop lower d.property⟩
    else none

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

private def rows (prev : Token) (levels : List Nat) (table : Bool) (xs : List Token) :
    Except String {ys // Rows prev levels table xs ys} := do
  match xs with
  | [] => return ⟨newline prev :: List.replicate (levels.length - 1) (dedent prev), .done⟩
  | t :: rest =>
    let ok ← plain t
    if same : prev.line = t.line then
      let ys ← rows t levels (within table t) rest
      return ⟨t :: ys.val, .same ok.down same ys.property⟩
    if later : prev.line < t.line then
      if inside : table = true then
        let ys ← rows t levels (within table t) rest
        return ⟨newline prev :: t :: ys.val, .continued ok.down later inside ys.property⟩
      else
        let s ← shift t levels
        let ys ← rows t s.val.2 (tableStart t rest) rest
        let step := Rows.next ok.down later (Bool.eq_false_iff.mpr inside) s.property ys.property
        return ⟨newline prev :: (s.val.1 ++ t :: ys.val), step⟩
    throw s!"out-of-order token at line {t.line}"

/-- Insert the markers justified by the located tokens of a logical module.
    The caller passes the production lexer stream up to its end marker. -/
def read (raw : List Token) : Except String {ts // Valid raw ts} := do
  match raw with
  | [] => return ⟨[], .empty⟩
  | t :: rest =>
    let ok ← plain t
    let s ← shift t [1]
    let ys ← rows t s.val.2 (tableStart t rest) rest
    return ⟨s.val.1 ++ t :: ys.val, .start ok.down s.property ys.property⟩

private theorem unwind_complete (h : Dedents col levels k next) :
    unwind col levels = some ⟨(k, next), h⟩ := by
  induction h with
  | here => simp [unwind]
  | pop lower d ih => simp [unwind, Nat.ne_of_lt lower, lower, ih]

private theorem shift_complete (h : Shift t levels marks next) :
    shift t levels = .ok ⟨(marks, next), h⟩ := by
  cases h with
  | deeper lower => simp [shift, lower, pure, Except.pure]
  | align d =>
    have popped := unwind_complete d
    cases d with
    | here => simp [shift, popped, bind, Except.bind, pure, Except.pure]
    | pop lower _ => simp [shift, Nat.not_lt.mpr (Nat.le_of_lt lower), popped, bind, Except.bind, pure, Except.pure]

private theorem rows_complete (h : Rows prev levels table ts ys) :
    rows prev levels table ts = .ok ⟨ys, h⟩ := by
  induction h with
  | done => rfl
  | same ok eq _ ih => simp [rows, plain, ok, eq, ih, bind, Except.bind, pure, Except.pure]
  | continued ok later inside _ ih =>
    cases inside
    simp [rows, plain, ok, later, Nat.ne_of_lt later, ih, bind, Except.bind, pure, Except.pure]
  | next ok later outside step _ ih =>
    simp [rows, plain, ok, later, outside, Nat.ne_of_lt later, shift_complete step, ih,
      bind, Except.bind, pure, Except.pure]

/-- Every valid insertion of layout markers is exactly the stream
    returned by the reader. -/
theorem read_complete (h : Valid raw ts) : read raw = .ok ⟨ts, h⟩ := by
  cases h with
  | empty => rfl
  | start ok step after =>
    simp [read, plain, ok, shift_complete step, rows_complete after, bind, Except.bind, pure, Except.pure]

theorem read_iff : (read raw).map Subtype.val = .ok ts ↔ Valid raw ts := by
  constructor
  · cases found : read raw with
    | error e => intro h; cases h
    | ok got => intro h; cases Except.ok.inj h; exact got.property
  · intro h; rw [read_complete h]; rfl

end ViveProofs.Grammar.Layout
