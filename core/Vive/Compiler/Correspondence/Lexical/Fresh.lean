-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Target

/-! A fresh symbolic input names the next response. Shifting every
    earlier reference preserves its interpretation under the extended
    valuation, including replies captured in nested operands. -/
namespace Vive.Compiler.Correspondence.Lexical
def Inputs.add (v : Inputs) (x : UInt64) : Inputs
  | 0 => x
  | n+1 => v n

def Term.shift : Term → Term
  | .lit x => .lit x
  | .input i => .input (i+1)
  | .bin op a b => .bin op a.shift b.shift
  | .quotient rem a b => .quotient rem a.shift b.shift
  | .select r a b x y => .select r a.shift b.shift x.shift y.shift

@[simp] theorem Term.eval_shift (t : Term) (v : Inputs) (w : UInt64) : t.shift.eval (v.add w) = t.eval v := by
  induction t <;> simp [shift,eval,Inputs.add, *]

def Test.shift (t : Test) := Test.mk t.relation t.left.shift t.right.shift

theorem Facts.shift {f : Facts} (h : f.holds v) : Facts.holds (f.map Test.shift) (v.add w) := by
  intro t hit
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
  simpa [Test.shift,Test.holds] using h x hx

def Cell.shift : Cell → Cell
  | .unknown => .unknown
  | .vacant => .vacant
  | .word t => .word t.shift

theorem Cell.shift_holds {c : Cell} (h : c.holds v slot) : c.shift.holds (v.add w) slot := by
  cases c <;> simp_all [shift,holds]

structure Journal where
  vars : Scope Term
  replies : Replies := []

def Journal.resume (j : Journal) (f : Scope → Computation α) (v : Inputs) :=
  (f (j.vars.eval v)).resume (j.replies.values v)

def replyTerm (ok : Bool) : Option Term := if ok then some (.input 0) else none

def Journal.reply (j : Journal) (ok : Bool) : Journal :=
  ⟨j.vars.mapValues Term.shift,j.replies.map (Option.map Term.shift) ++ [replyTerm ok]⟩

def Inputs.next (v : Inputs) (r : Option UInt64) := v.add (r.getD 0)

@[simp] theorem reply_value (v : Inputs) (r : Option UInt64) :
    (replyTerm r.isSome).map (Term.eval (v.next r)) = r := by cases r <;> rfl

@[simp] theorem Journal.vars_reply (j : Journal) (ok : Bool) (r) :
    (j.reply ok).vars.eval (v.next r) = j.vars.eval v := by
  simp [reply,Scope.eval,Scope.mapValues,Inputs.next,Function.comp_def]

private theorem values_shift (xs : Replies) :
    Replies.values (v.next r) (xs.map (Option.map Term.shift)) = Replies.values v xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [Replies.values,Inputs.next] at * <;> exact ih

@[simp] theorem Journal.replies_reply (j : Journal) (r : Option UInt64) :
    (j.reply r.isSome).replies.values (v.next r) = j.replies.values v ++ [r] := by
  simp only [reply,Replies.values,List.map_append,List.map_cons,List.map_nil,reply_value]
  rw [show List.map (Option.map (Term.eval (v.next r))) _ = _ from values_shift j.replies]

theorem Journal.respond {j : Journal} (pending : j.resume f v = .ask name args k) (r : Option UInt64) :
    (j.reply r.isSome).resume f (v.next r) = k r := by
  simp only [resume,vars_reply,replies_reply,Computation.resume_append]
  rw [show (f (j.vars.eval v)).resume _ = _ from pending]
  simp [Computation.resume]

end Vive.Compiler.Correspondence.Lexical
