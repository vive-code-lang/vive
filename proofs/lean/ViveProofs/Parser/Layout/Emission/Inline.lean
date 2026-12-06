-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Emission.Selectors
import ViveProofs.Grammar.Identifier

/-! A condition-first statement reuses the ordinary transfer boundary.
    A top-level value alternative keeps its own conditional grammar. -/
namespace ViveProofs.Parser.Layout.Emission
open Vive.Surface
open Vive.Surface.Frame.Logical.Layout (refusalEdge thenStatement? encloseStatement Emission Ending)
open Vive.Surface.Frame.Logical.Conditional (boundary)
open Vive.Surface.Frame.Logical.Layout.Line (word transfer pending arrow)

def OwnsElse (ts : Array Token) (i : Nat) :=
  let op := ts[i+1]!.text
  let arg := ts[i+2]!.text
  ∀ j, Conditional.First ts ["else"] 1 j → i+2 < j ∧ (op = "invoke" ∨ op = "guard") ∧
    ((Grammar.Lexical.Name arg false ∧ arg ≠ "in") ∨
     (op = "guard" ∧ (arg.front.isDigit = true ∨ arg = "!" ∨ arg = "~")))

def Inline.start (ts : Array Token) := if Has ts 0 "else" then 1 else 0

def Inline (ts : Array Token) (deep : Bool) (at_ : Nat) :=
  let start := Inline.start ts
  let branch := ts.extract start ts.size
  deep = false ∧ Has ts start "if" ∧ ∃ i, Open branch false ∧
    Transfer branch true false i ∧ Has branch i "then" ∧ OwnsElse branch i ∧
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
  repeat' refine and_congr_right fun _ => ?_
  simp only [OwnsElse,←Conditional.boundary_some]
  cases boundary branch ["else"] <;> simp only [pure_bind] <;> simp only [selected,Option.pure_def,word_iff,
    refusalEdge,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,or_assoc,show i+1+1 = i+2 from rfl,
    decide_eq_true_eq,Grammar.Lexical.name_iff,reduceCtorEq,Option.some.injEq,
    false_implies,implies_true,forall_const,true_and,forall_eq',and_assoc]

theorem Inline.nonempty (i : Inline ts deep pos) : 0 < (ts.extract (pos+1) ts.size).size := by
  obtain ⟨_,_,_,_,_,_,_,inside,rfl⟩ := i
  simp only [Array.size_extract,Nat.min_self]
  omega

def Closed : Ending → List Token → Prop
  | .complete, tail => tail = []
  | .semi at_, tail => tail = [at_.token ";"]
  | _, _ => False

/-- The child terminates before the closing brace. Both braces carry the
    first token's site, and the condition up to 'then' stays in place. -/
def Enclosed (ts : Array Token) (pos : Nat) (child e : Emission) :=
  let site := ts[0]!.toSite
  e.ending = .complete ∧ ∃ tail, Closed child.ending tail ∧
    e.tokens.toList = (ts.extract 0 pos).toList ++ [site.token "{"] ++ child.tokens.toList ++ tail ++ [site.token "}"]

theorem enclose_iff : encloseStatement path ts pos child = .ok e ↔ Enclosed ts pos child e := by
  unfold encloseStatement Enclosed
  cases h : child.ending <;> cases e <;>
    simp [Closed,Emission.write,h,Vive.Surface.failAt,←Array.toList_inj,and_comm,eq_comm]

end ViveProofs.Parser.Layout.Emission
