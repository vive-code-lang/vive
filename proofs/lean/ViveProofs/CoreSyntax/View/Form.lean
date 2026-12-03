-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.View.Region

/-! The recursive C-LEX-001 view-program grammar. Its derivations
    specify the exact access tree, including the extent and permission
    of each fork child. Tree height bounds the parser recursion. -/
namespace ViveProofs.CoreSyntax.View
open Vive.Memory
open Text
open Vive.Frontend.ViewSyntax

inductive Form : List String → Program → Prop where
  | skip : Form ["skip"] .skip
  | load (at_ : Natural raw i) : Form ["load",raw] (.access ⟨i,.load⟩)
  | store (at_ : Natural raw i) (value : Natural text v) : Form ["store",raw,text] (.access ⟨i,.store v⟩)
  | seq (left : Form xs a) (right : Form ys b) :
      Form (["seq","("] ++ xs ++ [")","("] ++ ys ++ [")"]) (.seq a b)
  | fork (first : Region x l) (left : Form xs a) (second : Region y r) (right : Form ys b) :
      Form (["fork","("] ++ x ++ xs ++ [")","("] ++ y ++ ys ++ [")"]) (.fork l a r b)

def height : Program → Nat
  | .skip | .access _ => 1
  | .seq a b | .fork _ a _ b => 1 + max (height a) (height b)

theorem height_pos (p : Program) : 0 < height p := by cases p <;> simp [height] <;> omega

theorem Form.height_le (h : Form words p) : height p ≤ words.length := by
  induction h <;> simp [height] <;> omega

private theorem shorter (h : 1 + max (height a) (height b) ≤ fuel + 1) :
    height a ≤ fuel ∧ height b ≤ fuel := by omega

theorem Form.read (h : Form words p) (fits : height p ≤ fuel) (rest : List String) :
    readView fuel (words ++ rest) = .ok (p,rest) := by
  induction h generalizing fuel rest
  all_goals cases fuel
  all_goals try {simp [height] at fits}
  case skip.succ => rfl
  case load.succ n =>
    rename_i at_
    simp [readView,literal_iff.mpr at_,pure,Except.pure,bind,Except.bind]
  case store.succ n =>
    rename_i at_ value
    simp [readView,literal_iff.mpr at_,literal_iff.mpr value,pure,Except.pure,bind,Except.bind]
  case seq.succ l r ih jh n =>
    obtain ⟨a,b⟩ := shorter fits
    simp [readView,symbol,List.append_assoc,ih a,jh b,pure,Except.pure,bind,Except.bind]
  case fork.succ first l second r ih jh n =>
    obtain ⟨a,b⟩ := shorter fits
    simp [readView,symbol,List.append_assoc,first.read,ih a,second.read,jh b,pure,Except.pure,bind,Except.bind]

end ViveProofs.CoreSyntax.View
