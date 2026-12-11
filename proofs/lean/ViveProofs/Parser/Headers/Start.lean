-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Normalize
import ViveProofs.Grammar.Identifier

/-! The argument position follows the declaration name, its optional
    generic arguments and placement hint. The type scan accounts for
    a paired closing angle without splitting the located source. -/
namespace ViveProofs.Parser.Headers.Direct
open Vive.Surface (Token)
open Vive.Surface.Frame.Logical (nameIndex argumentStart)
open Vive.Surface.Frame.Logical.Direct (depth afterTypes)

inductive Generic (tokens : Array Token) : Nat → Nat → Nat → Prop
  | end_ (no : tokens.size ≤ i+1) : Generic tokens i d i
  | closed (here : i+1 < tokens.size) (zero : depth d tokens[i].text = 0) : Generic tokens i d (i+1)
  | inside (here : i+1 < tokens.size) (nz : depth d tokens[i].text ≠ 0)
      (tail : Generic tokens (i+1) (depth d tokens[i].text) end_) : Generic tokens i d end_

theorem generic (ts : Array Token) (i d : Nat) : Generic ts i d (afterTypes ts i d) := by
  rw [afterTypes]
  split
  · rename_i here
    dsimp only
    split
    · exact .closed here (beq_iff_eq.mp ‹_›)
    · rename_i nz
      exact .inside here (by simpa using nz) (generic ts (i+1) _)
  · exact .end_ (by omega)
termination_by ts.size - i

theorem Generic.result (h : Generic ts i d j) : afterTypes ts i d = j := by
  induction h with
  | end_ no => rw [afterTypes,dif_neg (by omega)]
  | closed here zero => rw [afterTypes,dif_pos here]; simp [zero]
  | inside here nz _ ih => rw [afterTypes,dif_pos here]; simp [nz,ih]

theorem Generic.forward (h : Generic ts i d j) : i ≤ j := by induction h <;> omega

theorem Generic.bound (h : Generic ts i d j) (here : i < ts.size) : j < ts.size := by induction h <;> omega

def word (ts : Array Token) (i : Nat) := ts[i]?.map (·.text)

theorem name_index (ts : Array Token) : nameIndex ts =
    if (word ts 0 = some "private" ∨ word ts 0 = some "policy" ∨ word ts 0 = some "pub") ∧
        word ts 1 = some "fn" then 2 else 1 := by
  unfold nameIndex word
  cases ts[0]? <;> cases ts[1]? <;> simp

def Start (ts : Array Token) (i : Nat) :=
  let first := nameIndex ts + 1
  ∃ j, (if word ts first = some "<" then Generic ts first 0 j else first = j) ∧
    (if word ts j = some "cold" then j+1 else j) = i

theorem word_test (tok : String) : ts[i]?.any (·.text == tok) ↔ word ts i = some tok := by
  unfold word
  cases ts[i]? <;> simp

theorem start_iff : argumentStart ts = i ↔ Start ts i := by
  unfold argumentStart Start
  simp only [word_test]
  have eq {a b j} : Generic ts a b j ↔ afterTypes ts a b = j :=
    ⟨Generic.result,fun e => e ▸ generic ts _ _⟩
  simp only [eq]
  by_cases mark : word ts (nameIndex ts + 1) = some "<" <;> simp [mark]

theorem Start.forward (h : Start ts i) : nameIndex ts + 1 ≤ i := by
  obtain ⟨j,kind,rfl⟩ := h
  have le : nameIndex ts + 1 ≤ j := by
    split at kind
    · exact kind.forward
    · omega
  split <;> omega

theorem at_least_two (ts : Array Token) : 2 ≤ argumentStart ts := by
  have h := (start_iff.mp (rfl : argumentStart ts = _)).forward
  unfold nameIndex at h
  split at h <;> omega

end ViveProofs.Parser.Headers.Direct
