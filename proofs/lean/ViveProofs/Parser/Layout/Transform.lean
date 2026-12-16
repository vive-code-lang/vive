-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Rendering

/-! The layout judgment relates an input index and its active column
    stack to a suffix of the resulting token stream. Every dedent,
    scope delimiter, expanded line, and final marker is located.
    The initial scope uses the first token's site. -/
namespace ViveProofs.Parser.Layout
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout
open Grammar.Layout (Dedents indent dedent)

def Delimiter (t : Token) := t.text = "<indent>" ∨ t.text = "<dedent>" ∨ t.text = "\n" ∨ t.text = "<splice>"
instance : Decidable (Delimiter t) := by unfold Delimiter; infer_instance

def separator (t : Token) : List Token := if t.text = "\n" then [] else [t]

private theorem emitted_boundary (t : Token) (out : Array Token) :
    (boundary t out).toList = out.toList ++ separator t := by
  by_cases e : t.text = "\n" <;> simp [boundary,separator,e]

def aligned (first : Token) (level : Nat) (parents : List Nat) (k : Nat) (stack : List Nat) :=
  Dedents first.column (level::parents) k (first.column::stack)

def closes (t : Token) (n : Nat) := List.replicate n (dedent t)
def col (ts : Array Token) (i : Nat) := ts[i]!.column

def levelAt (ts : Array Token) (i j : Nat) (e : Emission) :=
  if e.ending.opens then col ts j else col ts i
def parentsAt (ts : Array Token) (i : Nat) (e : Emission) (stack : List Nat) :=
  if e.ending.opens then col ts i :: stack else stack

def remaining (ts : Array Token) (i : Nat) (values : MatchStack) :=
  values.dropWhile (·.1 > col ts i)

def directArm (ts : Array Token) (i : Nat) (values : MatchStack) :=
  match (remaining ts i values).head? with
  | some (c,kind) => if c == col ts i then kind else .statement
  | none => .statement

def valuesAt (ts : Array Token) (i j : Nat) (e : Emission) (values : MatchStack) :=
  let outer := remaining ts i values
  if !e.ending.opens then outer
  else if Frame.Logical.Layout.Line.valueHeader e.tokens then (levelAt ts i j e,.valueArm) :: outer
  else if Frame.Logical.Layout.Line.word e.tokens 0 "match" then (levelAt ts i j e,.arm) :: outer
  else outer

/-- Valid indentation and the exact ordered output, starting at a
    token boundary. The last array entry is the end marker. -/
inductive Rows (path : String) (ts : Array Token) (codes : Frame.Codes) :
    Nat → Nat → List Nat → MatchStack → List Token → Prop
  | done (last : ts.size ≤ i+1) :
      Rows path ts codes i level parents values (closes ts.back! parents.length ++ [dedent ts.back!,ts.back!])
  | delimiter (live : i+1 < ts.size) (pops : aligned ts[i]! level parents k stack)
      (br : Delimiter ts[i]!) (rest : Rows path ts codes (i+1) (col ts i) stack (remaining ts i values) suffix) :
      Rows path ts codes i level parents values (closes ts[i]! k ++ separator ts[i]! ++ suffix)
  | line (live : i+1 < ts.size) (pops : aligned ts[i]! level parents k stack)
      (plain : ¬Delimiter ts[i]!) (row : Printed path ts codes (directArm ts i values) i j e)
      (rest : Rows path ts codes j (levelAt ts i j e) (parentsAt ts i e stack) (valuesAt ts i j e values) suffix) :
      Rows path ts codes i level parents values (closes ts[i]! k ++ spelling e ++ suffix)

private theorem delimiter_iff : (x.text == "<indent>" || x.text == "<dedent>" || x.text == "\n" || x.text == "<splice>") = true ↔ Delimiter x := by
  simp [Delimiter,or_assoc]

private theorem armsAt_eq (c : Nat) (cs : MatchStack) :
    armsAt c cs = cs.dropWhile (·.1 > c) := by
  induction cs with
  | nil => rfl
  | cons d ds ih => by_cases h : c < d.1 <;> simp [armsAt,List.dropWhile,ih,h]

private theorem rowKind_eq (cs : MatchStack) (c : Nat) :
    rowKind c cs = match cs.head? with
      | some (d,kind) => if d == c then kind else .statement
      | none => .statement := by cases cs <;> rfl

private theorem step_iff (live : i+1 < ts.size) : walk path ts codes i level parents values acc = .ok result ↔
    ∃ k stack out, aligned ts[i]! level parents k stack ∧ out.toList = acc.toList ++ closes ts[i]! k ∧
      ((Delimiter ts[i]! ∧ walk path ts codes (i+1) (col ts i) stack (remaining ts i values) (boundary ts[i]! out) = .ok result) ∨
        (¬Delimiter ts[i]! ∧ ∃ j e, Printed path ts codes (directArm ts i values) i j e ∧
          walk path ts codes j (levelAt ts i j e) (parentsAt ts i e stack) (valuesAt ts i j e values) (e.write out) = .ok result)) := by
  rw [walk,dif_pos live]
  dsimp only
  have inside : i < ts.size := by omega
  rw [←getElem!_pos ts i inside,bind_result]
  simp only [armsAt_eq,rowKind_eq,enter,Prod.exists,align_iff,delimiter_iff,← print_iff live,aligned,closes,directArm,valuesAt,remaining,levelAt,parentsAt,col]
  split <;> simp_all only [bind_result,not_false_eq_true,not_true_eq_false,true_and,false_and,or_false,false_or]
  all_goals
    constructor
    · rintro ⟨out,ps,⟨k,d,bytes⟩,tail⟩
      refine ⟨k,ps,out,d,bytes,?_⟩
      first | exact tail | obtain ⟨e,h,tail⟩ := tail; exact ⟨_,e,⟨rfl,h⟩,tail⟩
    · rintro ⟨k,ps,out,d,bytes,tail⟩
      refine ⟨out,ps,⟨k,d,bytes⟩,?_⟩
      first | exact tail | obtain ⟨_,e,⟨rfl,h⟩,tail⟩ := tail; exact ⟨e,h,tail⟩

private theorem produced (h : walk path ts codes i level parents values acc = .ok result) :
    ∃ suffix, Rows path ts codes i level parents values suffix ∧ result.toList = acc.toList ++ suffix := by
  by_cases live : i+1 < ts.size
  · obtain ⟨k,stack,out,pops,aligned,tail⟩ := (step_iff live).mp h
    rcases tail with ⟨delim,tail⟩ | ⟨plain,j,e,row,tail⟩
    · obtain ⟨suffix,rest,eq⟩ := produced tail
      exact ⟨_,.delimiter live pops delim rest,by simpa [emitted_boundary,aligned,List.append_assoc] using eq⟩
    · have progress := row.extent.progress live
      obtain ⟨suffix,rest,eq⟩ := produced tail
      exact ⟨_,.line live pops plain row rest,by simpa [writes,aligned,List.append_assoc] using eq⟩
  · rw [walk,dif_neg live] at h
    cases h
    exact ⟨_,.done (by omega),by simp only [final_tokens,closes,List.append_assoc]⟩
termination_by ts.size - i

theorem Rows.walk (rows : Rows path ts codes i level parents values suffix)
    (eq : result.toList = acc.toList ++ suffix) : walk path ts codes i level parents values acc = .ok result := by
  induction rows generalizing acc with
  | @done i level parents values last =>
    rw [Vive.Surface.Frame.Logical.Layout.walk,dif_neg (by omega)]
    have same := final_tokens ts.back! parents acc
    simp only [closes,←List.append_assoc] at eq
    exact congrArg Except.ok (Array.toList_inj.mp (same.trans eq.symm))
  | delimiter live pops br _ ih =>
    apply (step_iff live).mpr
    refine ⟨_,_,(acc.toList ++ closes _ _).toArray,pops,rfl,.inl ⟨br,ih ?_⟩⟩
    simpa [emitted_boundary,List.append_assoc] using eq
  | line live pops plain row _ ih =>
    apply (step_iff live).mpr
    refine ⟨_,_,(acc.toList ++ closes _ _).toArray,pops,rfl,.inr ⟨plain,_,_,row,ih ?_⟩⟩
    simpa [writes,List.append_assoc] using eq

theorem walk_iff : walk path ts codes i level parents values acc = .ok result ↔
    ∃ suffix, Rows path ts codes i level parents values suffix ∧ result.toList = acc.toList ++ suffix :=
  ⟨produced,fun ⟨_,rows,eq⟩ => rows.walk eq⟩

/-- The entire layout expansion for a sequence with a terminal marker. -/
def DelimitedBody (path : String) (ts : Array Token) (codes : Frame.Codes) (result : Array Token) :=
  ∃ suffix, Rows path ts codes 0 (col ts 0) [] [] suffix ∧ result.toList = indent ts[0]! :: suffix

theorem read_iff : Vive.Surface.Frame.Logical.Layout.read path ts codes = .ok result ↔ DelimitedBody path ts codes result :=
  walk_iff

end ViveProofs.Parser.Layout
