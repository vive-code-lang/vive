-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Calls.Runs
import ViveProofs.Grammar.Layout.Rules

/-! The production array lookahead and the logical offside rule
    consult the same source after the binder. A tuple followed by
    a group name stops on its own row, so the next row can be
    normalized as a whitespace-separated call. -/
namespace ViveProofs.Parser.Layout.Calls
open Vive.Surface
open Vive.Surface.Frame.Logical.Calls
open Grammar.Layout (afterPlain afterBinder tableStart)

private theorem remaining (delimiter : String) (ts : Array Token) (i : Nat) :
    ts.toList.drop (through ts.size (fun j => ts[j]!.text != delimiter) i) =
      (ts.toList.drop i).dropWhile (·.text != delimiter) := by
  rw [through]
  by_cases live : i < ts.size
  · have head : ts.toList.drop i = ts[i]! :: ts.toList.drop (i+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using live),getElem!_pos ts i live]
      simp
    by_cases more : ts[i]!.text != delimiter
    · simp only [live,decide_true,more,Bool.true_and,↓reduceIte,head,List.dropWhile_cons]
      exact remaining delimiter ts (i+1)
    · simp [live,more,head]
  · have empty : ts.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt live)
    simp [live,empty]
termination_by ts.size-i

private theorem afterPlain_eq (ts : Array Token) (i : Nat) :
    afterPlain (ts.toList.drop i) =
    ts.toList.drop (through ts.size (fun j => ts[j]!.text != "in" || nameFollows ts[j-1]!) (i+1)) := by
  rw [through]
  by_cases live : i+1 < ts.size
  · have head : ∀ k < ts.size, ts.toList.drop k = ts[k]! :: ts.toList.drop (k+1) := by
      intro k h
      rw [List.drop_eq_getElem_cons (by simpa using h),getElem!_pos ts k h]
      simp
    rw [head i (by omega),head (i+1) live,afterPlain,←head (i+1) live]
    simp only [live,decide_true,Bool.true_and,Nat.add_sub_cancel]
    split
    · exact afterPlain_eq ts (i+1)
    · rfl
  · simp only [live,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    have empty : ts.toList.drop (i+1) = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt live)
    rw [empty]
    by_cases last : i < ts.size
    · rw [List.drop_eq_getElem_cons (by simpa using last),empty]
      rfl
    · have empty' : ts.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt last)
      rw [empty']
      rfl
termination_by ts.size-i

theorem after_eq (ts : Array Token) (i : Nat) :
    afterBinder (ts.toList.drop (i+1)) = ts.toList.drop (afterBinderAt ts i) := by
  unfold afterBinder afterBinderAt
  simp only [List.getElem?_drop,Array.getElem?_toList,List.drop_drop]
  split
  · rw [←remaining,List.drop_drop]
  · exact afterPlain_eq ts (i+2)

theorem literal_eq (ts : Array Token) (i : Nat) :
    literal ts i = tableStart ts[i]! (ts.toList.drop (i+1)) := by
  simp only [literal,tableStart,after_eq,List.getElem?_drop,Array.getElem?_toList,Nat.add_zero]

def Table (ts : Array Token) (i : Nat) :=
  let tail := afterBinder (ts.toList.drop (i+1))
  ts[i]!.text = "static" ∧ (ts[i+1]?.map Token.text = some "for" ∨ ts[i+1]?.map Token.text = some "expand") ∧
    tail[0]?.map Token.text = some "in" ∧ tail[1]?.map Token.text = some "["

private theorem marker (t : Option Token) (s : String) : t.any (·.text == s) ↔ t.map Token.text = some s := by
  cases t <;> simp

theorem literal_iff : literal ts i = true ↔ Table ts i := by
  rw [literal_eq]
  simp only [tableStart,loopHead,literalSource,Table,List.getElem?_drop,Array.getElem?_toList,Nat.add_zero,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,marker,and_assoc]

theorem Table.source (h : Table ts i) : ts[afterBinderAt ts i + 1]?.map Token.text = some "[" := by
  simpa only [after_eq,List.getElem?_drop,Array.getElem?_toList] using h.2.2.2

theorem scalar (h : ts[i+2]?.map Token.text ≠ some "(") (ready : ¬nameFollows ts[i+2]!)
    (mark : ts[i+3]!.text = "in") :
    afterBinderAt ts i = i+3 := by
  rw [afterBinderAt,if_neg (mt (marker _ _).mp h),through]
  simp [mark,ready]

/-- Before the separator, a bare "in" is a binder only at a required name. -/
inductive Binders : Token → List Token → Prop where
  | stop (ready : ¬nameFollows prev) : Binders prev []
  | more (name : t.text ≠ "in" ∨ nameFollows prev) (tail : Binders t xs) : Binders prev (t :: xs)

theorem plain (opening : (name : Token).text ≠ "(") (body : Binders name params)
    (mark : (in_ : Token).text = "in") :
    afterBinder (next :: name :: params ++ in_ :: rest) = in_ :: rest := by
  suffices afterPlain (name :: params ++ in_ :: rest) = in_ :: rest by simpa [afterBinder,opening]
  clear opening
  induction body with
  | stop ready => simp [afterPlain,mark,ready]
  | more name _ ih => cases name <;> simp_all [afterPlain]

theorem tuple (opening : (op : Token).text = "(") (body : ∀ t ∈ params, (t : Token).text ≠ ")")
    (closing : (close : Token).text = ")") :
    afterBinder (next :: op :: params ++ close :: rest) = rest := by
  have contents : ∀ t ∈ params, (t : Token).text != ")" := fun t mem => by simp [body t mem]
  simp [afterBinder,opening,List.dropWhile_append_of_pos contents,closing]

theorem named (opening : (op : Token).text = "(") (body : ∀ t ∈ params, (t : Token).text ≠ ")")
    (closing : (close : Token).text = ")") (group : (source : Token).text ≠ "[") :
    tableStart head (next :: op :: params ++ close :: mark :: source :: rest) = false := by
  rw [tableStart,tuple opening body closing]
  simp [literalSource,group]

end ViveProofs.Parser.Layout.Calls
