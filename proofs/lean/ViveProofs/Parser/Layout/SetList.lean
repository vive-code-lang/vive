-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.SetList
import ViveProofs.Parser.Layout.Calls.Runs
import ViveProofs.Parser.Layout.Separators
import ViveProofs.Parser.Cursor

/-! A comma belongs precisely before each cell after the first in a
    complete plain list of literals and static bindings. -/
namespace ViveProofs.Parser.Layout.SetList
open Vive.Surface
open Frame.Logical.SetList

def Closed (ts : Array Token) (start stop : Nat) :=
  Calls.Run ts.size (cell ts start) (start+1) stop ∧ start+2 < stop ∧
    ts[stop]?.any (·.text == "]")

theorem close_iff (inside : start < ts.size) : close? ts start = some stop ↔ Closed ts start stop := by
  unfold Closed close?
  rw [← Calls.through_iff (by omega)]
  dsimp only
  constructor
  · intro ok
    split at ok
    · rename_i valid
      cases ok
      simpa using valid
    · contradiction
  · rintro ⟨rfl,wide,closed⟩
    simp [wide,closed]

def Signed (sign number : Token) : Prop :=
  sign.text = "-" ∧ sign.line = number.line ∧ sign.endColumn = number.column ∧ number.text.front.isDigit

theorem Closed.item (h : Closed ts start stop) (low : start < i) (high : i < stop) :
    Signed ts[i-1]! ts[i]! ∨
      ((ts[i]!.text.front.isDigit ∨ Vive.Identifier.valid ts[i]!.unquoted.text true ∨
        (∃ n, ts[i+1]? = some n ∧ Signed ts[i]! n) ∨
        Frame.Family.groupCell ts[i]!.text ∨ Frame.Family.pathCell ts[i]!.text true) ∧
       (i = start+1 ∨ ts[i]!.line ≠ (spellingEnd ts[i-1]!).1 ∨ (spellingEnd ts[i-1]!).2 < ts[i]!.column)) := by
  have hit := h.1.accepts i low high
  let pair := fun (s n : Token) =>
    s.text == "-" && s.line == n.line && s.endColumn == n.column && n.text.front.isDigit
  change (pair ts[i-1]! ts[i]! ||
    ((ts[i]!.text.front.isDigit || Vive.Identifier.valid ts[i]!.unquoted.text true || ts[i+1]?.any (pair ts[i]!) ||
      Frame.Family.groupCell ts[i]!.text || Frame.Family.pathCell ts[i]!.text true) &&
     (i == start+1 || Column.separated ts i))) = true at hit
  cases next : ts[i+1]? <;> simpa [next,pair,Signed,Column.separated,atEnd_eq,and_assoc,or_assoc] using hit

def BeforeClose (ts : Array Token) (j k : Nat) :=
  header ts j ∧ ∃ stop, Closed ts j stop ∧ k < stop

def Internal (ts : Array Token) (i : Nat) :=
  (∃ j, j+2 ≤ i ∧ BeforeClose ts j i) ∧ ts[i-1]!.text ≠ "-"

private def Covers (ts : Array Token) (i stop : Nat) :=
  ∀ k, k < stop ↔ ∃ j, j+2 < i ∧ BeforeClose ts j k

private theorem next (live : i < ts.size) (h : Covers ts i stop) :
    Covers ts (i+1) (listEnd ts i stop) := by
  intro k
  have part (j : Nat) : j+2 < i+1 ↔ j+2 < i ∨ j+2 = i := by omega
  simp only [part,or_and_right,exists_or,←h k]
  by_cases wide : 2 ≤ i
  · have at_ (j : Nat) : j+2 = i ↔ j = i-2 := by omega
    simp only [at_,exists_eq_left,BeforeClose,←close_iff (by omega : i-2 < ts.size),listEnd]
    cases header ts (i-2) <;> cases close? ts (i-2) <;> simp <;> omega
  · have none (j : Nat) : j+2 ≠ i := by omega
    simp [none,listEnd,show i-2 = 0 by omega,header]

open Separators

/-- The order is unchanged. Each internal cell receives a single
    comma bearing the site of the token it precedes. -/
inductive Punctuated (ts : Array Token) : Nat → List Token → List Token → Prop
  | nil : Punctuated ts i [] []
  | cons (b : Bool) (comma : b ↔ Internal ts i) (rest : Punctuated ts (i+1) xs ys) :
      Punctuated ts i (t::xs) (column (if b then .comma else .none) t ++ ys)

private def prior (ts : Array Token) (i : Nat) (out : Array Token) :=
  if out.isEmpty then ts.toList.take i else out.toList

private theorem placed (ts : Array Token) (i stop : Nat) (out) (h : Covers ts i stop) :
    ∃ ys, Punctuated ts i (ts.toList.drop i) ys ∧
      (Frame.Logical.SetList.insert ts i stop out).toList = prior ts i out ++ ys := by
  rw [Frame.Logical.SetList.insert]
  split
  · rename_i live
    let stop' := listEnd ts i stop
    let b := decide (i < stop') && ts[i-1]!.text != "-"
    have carry : Covers ts (i+1) stop' := next live h
    have comma : b ↔ Internal ts i := by
      simp [b,Internal,carry i,Nat.lt_succ_iff]
    let acc := if b then
        ((if out.isEmpty then ts.extract 0 i else out).push (ts[i].toSite.token ",")).push ts[i]
      else if out.isEmpty then out else out.push ts[i]
    obtain ⟨ys,rest,eq⟩ := placed ts (i+1) stop' acc carry
    rw [List.drop_eq_getElem_cons (show i < ts.toList.length by simpa),show ts.toList[i] = ts[i] from rfl]
    refine ⟨_,.cons b comma rest,?_⟩
    change (Frame.Logical.SetList.insert ts (i+1) stop' acc).toList = _
    rw [eq]
    cases mark : b <;> cases empty : out.isEmpty <;>
      simp [prior,acc,mark,empty,column,List.append_assoc,
        List.take_succ_eq_append_getElem (show i < ts.toList.length by simpa)]
  · rename_i done
    have end_ : ts.toList.length ≤ i := by simpa using Nat.le_of_not_gt done
    rw [List.drop_eq_nil_of_le end_]
    exact ⟨[],.nil,by split <;> simp_all [prior,List.take_of_length_le end_]⟩
termination_by ts.size-i

theorem punctuated (ts : Array Token) : Punctuated ts 0 ts.toList (delimit ts).toList := by
  obtain ⟨ys,ok,eq⟩ := placed ts 0 0 #[] (by simp [Covers])
  simpa [delimit,eq,prior] using ok

theorem delimited (ts : Array Token) : Spaced ts.toList (delimit ts).toList := by
  have spaced {i xs ys} (h : Punctuated ts i xs ys) : Spaced xs ys := by
    induction h with
    | nil => exact .nil
    | cons _ _ _ ih => exact .cons _ ih
  exact spaced (punctuated ts)

end ViveProofs.Parser.Layout.SetList
