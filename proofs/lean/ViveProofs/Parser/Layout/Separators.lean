-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Inputs

/-! Expanding a positional group keeps every token in order. Each
    inserted comma or repeated mode belongs to the next token's site. -/
namespace ViveProofs.Parser.Layout.Separators
open Vive.Surface Frame.Logical
open Arguments (Separator enter write expand)

def column (before : Separator) (t : Token) : List Token :=
  match before with
  | .none => [t]
  | .comma => [t.toSite.token ",",t]
  | .inherit mode => [t.toSite.token ",",t.toSite.token mode.spelling,t]

inductive Spaced : List Token → List Token → Prop
  | nil : Spaced [] []
  | cons (before : Separator) (rest : Spaced xs ys) : Spaced (t :: xs) (column before t ++ ys)

theorem Spaced.refl (xs) : Spaced xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons .none ih

theorem Spaced.last (h : Spaced xs ys) : ys.getLast? = xs.getLast? := by
  induction h with
  | nil => rfl
  | cons mark _ ih => cases mark <;> simp [column,List.getLast?_cons,ih]

theorem Spaced.member (h : Spaced xs ys) (hit : u ∈ ys) :
    u ∈ xs ∨ ∃ t ∈ xs, ∃ word ∈ [",","edit","move"], t.toSite.token word = u := by
  induction h with
  | nil => cases hit
  | @cons xs ys t mark _ ih =>
    rcases List.mem_append.mp hit with first | rest
    · have original : t ∈ t :: xs := .head _
      have extra (w) (allowed : w ∈ [",","edit","move"]) :
          ∃ v ∈ t :: xs, ∃ word ∈ [",","edit","move"], v.toSite.token word = t.toSite.token w :=
        ⟨t,original,w,allowed,rfl⟩
      have mode (m : Arguments.Access) : m.spelling ∈ [",","edit","move"] := by cases m <;> decide
      cases mark <;> simp [column] at first
      all_goals rcases first with rfl | rfl | rfl <;>
        first | exact .inl original | exact .inr (extra _ (by first | exact mode _ | simp))
    · rcases ih rest with old | ⟨k,mem,marks⟩
      · exact .inl (.tail t old)
      · exact .inr ⟨k,.tail t mem,marks⟩

private theorem written (mark : Separator) (t : Token) (out : Array Token) :
    (write t mark out).toList = out.toList ++ column mark t := by
  cases mark <;> simp [write,column]

private theorem suffix (ts rest i out s outer) :
    ∃ ys, Spaced rest ys ∧ (expand ts rest i out s outer).toList = out.toList ++ ys := by
  induction rest generalizing i out s outer with
  | nil => exact ⟨[],.nil,by simp [expand]⟩
  | cons t rest ih =>
    let next := enter ts i s outer
    obtain ⟨ys,ok,done⟩ := ih (i+1) (write t next.2.2 out) next.1 next.2.1
    refine ⟨_,.cons next.2.2 ok,?_⟩
    rw [expand,done,written,List.append_assoc]

theorem expanded (ts : Array Token) (s) :
    Spaced ts.toList (expand ts ts.toList 0 #[] s []).toList := by
  obtain ⟨ys,h,eq⟩ := suffix ts ts.toList 0 #[] s []
  simpa [eq] using h

theorem marked (ts : Array Token) : Spaced ts.toList (markedInputs ts).toList := by
  unfold markedInputs
  split
  · simpa [Array.emptyWithCapacity_eq] using expanded ts {}
  · exact .refl _

end ViveProofs.Parser.Layout.Separators
