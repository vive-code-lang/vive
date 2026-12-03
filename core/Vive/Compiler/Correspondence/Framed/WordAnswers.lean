-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Predicates
import Vive.Compiler.Correspondence.Framed.Captured
import Vive.Compiler.Correspondence.Framed.Conditions

/-! Interpret each word test in a condition by the unsigned relation
    written in its source expression. A scalar in condition position
    is compared with zero. -/
namespace Vive.Compiler.Correspondence.Framed.Condition
open Core Reference
open Frame.Order (Performs)

def relation : Surface.Expr → String
  | .binary op .. => if (Surface.comparison? op.text).isSome then op.text else "!="
  | _ => "!="

namespace Words

private def test (w : Words) (left right : Arg) : Frame.Predicate :=
  ⟨w.operator,false,left,right,0,.result 1 0,none⟩

def meaning (w : Words) := (w.test (.lit 0) (.lit 0)).relation

def Truth (w : Words) (script : Frame.Script) (slots : Slots) (v : Bool) :=
  ∃ left right x y test_, Capture.operand script w.left = .ok left ∧ Capture.operand script w.right = .ok right ∧
    readArg slots left = .ok x ∧ readArg slots right = .ok y ∧ w.meaning = some test_ ∧
    (test_.holds x.toNat y.toNat ↔ v = true)

private def mark (rev v : Bool) : Nat := if xor rev v then 1 else 0

def compares (w : Words) (p : Frame.Order.Program) (i : Nat) (rev : Bool) : Bool :=
  match Capture.operand p.script w.left,Capture.operand p.script w.right,(p.read i : Option Instr) with
  | .ok l,.ok r,some (.step (.cmp cmp x y) ..) => decide ((w.test l r).Pair cmp x y (mark rev true) (mark rev false))
  | _,_,_ => false

private theorem evaluated (run : Performs g dec policy slots (.cmp cmp x y) sample status t) :
    ∃ a b, readArg slots x = .ok a ∧ readArg slots y = .ok b ∧ status = cmp.eval a b := by
  cases run with
  | denied allowed => cases allowed
  | scheduled effect => cases effect
  | primitive h =>
    obtain ⟨a,l,rest⟩ := Result.bind_ok h
    obtain ⟨b,r,done⟩ := Result.bind_ok rest
    cases done
    exact ⟨a,b,l,r,rfl⟩

theorem correct {w : Words} (ok : w.compares p i rev = true) (hit : p.read i = some (.step op y n))
    (run : Performs p.graph dec policy slots op event v t) : w.Truth p.script slots (xor rev v) := by
  unfold compares at ok
  split at ok
  · rename_i a b cmp left right y' n' l r site
    obtain ⟨rfl,_,_⟩ := IR.Instruction.step.inj (Option.some.inj (hit.symm.trans site))
    obtain ⟨x,z,hx,hz,rfl⟩ := evaluated run
    have true_ := (of_decide_eq_true ok).outcome hx hz
    have eq : (if cmp.eval x z then mark rev true else mark rev false) = mark rev (cmp.eval x z) := by
      cases cmp.eval x z <;> rfl
    rw [eq] at true_
    obtain ⟨u,v,rel,l',r',h,tr⟩ := true_
    refine ⟨a,b,u,v,rel,l,r,l',r',h,?_⟩
    cases bit : xor rev (cmp.eval x z) <;> simp [mark,bit,Frame.destination,test] at tr ⊢ <;> assumption
  · contradiction

def source (w : Words) : Surface.Expr → Option String
  | .literal _ n => some (toString n)
  | e => w.scope.word? e

/-- Direct literals and plain word places retain their lexical
    identity. A bare word used as a condition is tested against zero. -/
def operands (w : Words) (e : Surface.Expr) :=
  match e with
  | .binary t a b => if (Surface.comparison? t.text).isSome then (w.source a,w.source b) else (none,some "0")
  | _ => (w.source e,some "0")

abbrev Preserved (s : Frame.Script) (first test_ : Nat) (src held : Arg) :=
  (src = held ∧ (first = test_ ∨ (src matches .lit _) = true)) ∨
    ∃ r ∈ s.reads, r.start = first ∧ first < test_ ∧ test_ ≤ r.stop ∧ src = .reg r.place ∧ held = .reg r.saved

def Before (w : Words) (s : Frame.Script) (first test_ : Nat) (name : String) :=
  match Capture.operand s name,Capture.operand s w.left with
  | .ok src,.ok held => Preserved s first test_ src held
  | _,_ => False

instance : Decidable (Before w s first test_ name) := by unfold Before; split <;> infer_instance

abbrev Sources (w : Words) (e : Surface.Expr) (s : Frame.Script) (first test_ : Nat) :=
  (∀ n ∈ (w.operands e).1.toList, w.Before s first test_ n) ∧
    (∀ n ∈ (w.operands e).2.toList, w.right = n)

end Words

def Atom.agrees (atom : Atom Nat) (e : Surface.Expr) (p : Frame.Order.Program) :=
  match atom.words?,atom.test? with
  | none,none => true
  | some _,none => false
  | words,some (i,rev) =>
    (atom.first ≤ i && i < atom.last) && words.all fun (w : Words) => w.operator == relation e && (w.compares p i rev && decide (w.Sources e p.script atom.first i))

theorem Atom.test {a : Atom Nat} (ok : a.agrees e p = true) (words : a.words? = some w) :
    ∃ i rev, a.test? = some (i,rev) ∧ w.operator = relation e ∧ w.compares p i rev = true ∧ w.Sources e p.script a.first i := by
  cases loc : a.test? with
  | none => simp [agrees,words,loc] at ok
  | some mark =>
    obtain ⟨i,rev⟩ := mark
    simp [agrees,words,loc] at ok
    refine ⟨i,rev,rfl,?_⟩
    simpa [Words.Sources] using ok.2

end Vive.Compiler.Correspondence.Framed.Condition
