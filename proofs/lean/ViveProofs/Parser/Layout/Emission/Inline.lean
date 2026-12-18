-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Selectors

/-! A condition-first statement reuses the ordinary transfer boundary.
    A top-level value alternative keeps its own conditional grammar. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (thenStatement? encloseStatement Emission Ending)
open Vive.Surface.Frame.Logical.Conditional (boundary)
open Vive.Surface.Frame.Logical.Layout.Line (word transfer pending)

def Inline.start (ts : Array Token) := if Has ts 0 "else" then 1 else 0

def Inline (ts : Array Token) (deep : Bool) (at_ : Nat) :=
  let start := Inline.start ts
  let branch := ts.extract start ts.size
  deep = false ∧ Has ts start "if" ∧ ∃ i, Open branch false ∧
    Transfer branch true false i ∧ Has branch i "then" ∧
    i+start+1 < ts.size ∧ i+start = at_

private theorem selected {p : Prop} [Decidable p] (f : Unit → Option α) :
    (guard p >>= f) = some x ↔ p ∧ f () = some x := by
  by_cases h : p <;> simp [guard,h]; intro e;cases e

private theorem binds (m : Option α) (f : α → Option β) :
    (m >>= f) = some x ↔ ∃ i, m = some i ∧ f i = some x := Option.bind_eq_some

theorem inline_iff : thenStatement? ts deep = some pos ↔ Inline ts deep pos := by
  unfold thenStatement? Inline
  simp only [selected,Bool.not_eq_true',word_iff,beq_iff_eq]
  let start := Inline.start ts
  let branch := ts.extract start ts.size
  have slice : (if start = 0 then ts else branch) = branch := by
    unfold branch
    split <;> simp_all only [Array.extract_size]
  simp only [show (if Has ts 0 "else" then 1 else 0) = start from rfl,
    show Inline.start ts = start from rfl,slice,show ts.extract start ts.size = branch from rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [binds]
  refine exists_congr fun i => ?_
  simp only [selected,transfer_iff,Transfer,pending_iff,true_and,and_assoc]
  simp only [Option.pure_def,Option.some.injEq,decide_eq_true_eq]

theorem Inline.nonempty (i : Inline ts deep pos) : 0 < (ts.extract (pos+1) ts.size).size := by
  obtain ⟨_,_,_,_,_,_,inside,rfl⟩ := i
  simp only [Array.size_extract,Nat.min_self]
  omega

def Alternate (ts : Array Token) (deep : Bool) :=
  deep = false ∧ Has ts 0 "else" ∧ ∃ t, ts[1]? = some t ∧ t.text ≠ "if" ∧
    ((Grammar.Lexical.Name t.text false ∨ Frame.privateName t.text) ∨
        (t.text.front = '`' ∧ Grammar.Lexical.Name (Vive.Identifier.inside t.text) true))

def Child (ts : Array Token) (deep : Bool) (pos : Nat) :=
  (Alternate ts deep ∧ pos = 0) ∨ (¬Alternate ts deep ∧ Inline ts deep pos)

theorem child_iff : Frame.Logical.Layout.inlineStatement? ts deep = some pos ↔ Child ts deep pos := by
  have test : (!deep && word ts 0 "else" && ts[1]?.any (fun t => t.text != "if" && Frame.placeWord t.text)) = true ↔
      Alternate ts deep := by
    cases h : ts[1]? <;> simp [Alternate,h,word_iff,Frame.placeWord,Frame.quotedName,Frame.placeName,Grammar.Lexical.name_iff,and_assoc]
  by_cases h : Alternate ts deep
  · simp only [Frame.Logical.Layout.inlineStatement?,test,h,if_true,Option.some.injEq,Child,true_and,not_true_eq_false,
      false_and,or_false]
    exact eq_comm
  · simp [Frame.Logical.Layout.inlineStatement?,test,h,Child,inline_iff]

theorem Child.nonempty (h : Child ts deep pos) : 0 < (ts.extract (pos+1) ts.size).size := by
  rcases h with ⟨⟨_,_,t,at_,_⟩,rfl⟩|⟨_,branch⟩
  · obtain ⟨inside,_⟩ := Array.getElem?_eq_some_iff.mp at_
    simp only [Array.size_extract,Nat.min_self]
    omega
  · exact branch.nonempty

def Closed : Ending → List Token → Prop
  | .complete, tail => tail = []
  | .semi at_, tail => tail = [at_.token ";"]
  | _, _ => False

def pattern (ts : Array Token) (i : Nat) :=
  ts[0]!.toSite.token "case" :: (ts.extract 0 (i+1)).toList

theorem caseHead_eq : (Frame.Logical.Layout.Line.caseHead ts i).toList = pattern ts i := by
  simp [Frame.Logical.Layout.Line.caseHead,pattern]

def inlineHead (ts : Array Token) (pos : Nat) :=
  if Has ts pos "=>" then pattern ts pos else (ts.extract 0 (max pos 1)).toList

theorem inlineHead_eq : (Frame.Logical.Layout.inlineHeader ts pos).toList = inlineHead ts pos := by
  simp only [Frame.Logical.Layout.inlineHeader,inlineHead,word_iff]
  split <;> simp [caseHead_eq]

/-- An inline arm retains the pattern and arrow. An inline branch retains
    its condition or leading 'else'. Both enclose the entire child. -/
def Enclosed (ts : Array Token) (pos : Nat) (child e : Emission) :=
  let site := ts[0]!.toSite
  e.ending = .complete ∧ ts[pos]!.lexical ∧ ∃ tail, Closed child.ending tail ∧
    e.tokens.toList = inlineHead ts pos ++ [site.token "<indent>"] ++ child.tokens.toList ++ tail ++ [site.token "<dedent>"]

theorem enclose_iff : encloseStatement path ts pos child = .ok e ↔ Enclosed ts pos child e := by
  unfold encloseStatement Enclosed
  cases lexical : ts[pos]!.lexical <;> cases h : child.ending <;> cases e <;>
    simp [Closed,Emission.write,h,lexical,Vive.Surface.failAt,inlineHead_eq,←Array.toList_inj,and_comm,eq_comm]

end ViveProofs.Parser.Layout.Emission
