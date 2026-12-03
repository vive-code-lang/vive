-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Selection

/-! A scalar word assignment computes its full expression before
    writing its destination. -/

namespace ViveProofs.Renderer.Words
open Vive.Core Native Reference Reference.Machine
open Vive.C.Scalar
open Renderer.Workers
open ScalarC.Workers (Formula WordArg layout)
variable {w : Worker} {addr : Address} {store : Store} {slots : Slots}
variable {cmp : Cmp} {x y : Arg} {a b : UInt64} {f : Formula} {dst pc yes no : Nat} {q : CheckedProc}

theorem arg_value (live : Aligned w addr store slots) (typed : WordArg w x)
    (link : (layout w).arg x = some e) (found : readArg slots x = .ok a) :
    WordVal ((State.mk store temps).lookup addr) e a := by
  cases x with
  | lit n =>
    cases found
    cases Option.some.inj link
    exact eval_literal (word_range _)
  | reg i =>
    obtain ⟨v,var,ty⟩ := Option.map_eq_some'.mp typed
    simp [layout,ScalarC.Homes.arg,var] at link
    subst e
    exact live.load var ty found

def value (slots : Slots) : Formula → Result UInt64
  | .word x => readArg slots x
  | .zeros side x => do return side.count (← readArg slots x)
  | .binary f x y => do return f.eval (← readArg slots x) (← readArg slots y)
  | .select op x y t n => do
    let a ← readArg slots x
    let b ← readArg slots y
    let u ← readArg slots t
    let v ← readArg slots n
    return if op.eval a b then u else v

theorem formula_run (got : value slots f = .ok n) :
    runOp policy slots m (f.source dst) = .ok ⟨true,slots.set! dst (some (.word n)),m⟩ := by
  cases f with
  | word x =>
    change readArg slots x = .ok n at got
    simp [Formula.source,runOp,got,bind,Except.bind,pure,Except.pure]
  | zeros side x =>
    obtain ⟨_,read,got⟩ := Result.bind_ok got
    cases got
    simp [Formula.source,runOp,read,bind,Except.bind,pure,Except.pure]
  | binary op x y =>
    obtain ⟨_,left,got⟩ := Result.bind_ok got
    obtain ⟨_,right,got⟩ := Result.bind_ok got
    cases got
    simp [Formula.source,runOp,left,right,bind,Except.bind,pure,Except.pure]
  | select op x y t e =>
    obtain ⟨a,left,got⟩ := Result.bind_ok got
    obtain ⟨b,right,got⟩ := Result.bind_ok got
    obtain ⟨_,u,got⟩ := Result.bind_ok got
    obtain ⟨_,v,got⟩ := Result.bind_ok got
    cases got
    cases test : op.eval a b <;> simp [Formula.source,runOp,left,right,u,v,test,bind,Except.bind,pure,Except.pure]

theorem formula_advance (hit : q.code[pc]? = some (.step (f.source dst) yes no)) (got : value slots f = .ok n) :
    advance graph policy ⟨q,pc,slots⟩ [] m = .ok (.next ⟨q,yes,slots.set! dst (some (.word n))⟩ [] m) := by
  have ran := formula_run (dst := dst) (policy := policy) (m := m) got
  cases f <;> simp only [Formula.source] at ran <;>
    simp [advance,hit,Formula.source,ran,bind,Except.bind,pure,Except.pure]

private theorem zeros {get : Lookup} (side : Vive.BitEnd) (read : WordVal get term n) :
    WordVal get (.wordCount (.full side) term) (side.count n) := by
  unfold WordVal Eval at read ⊢
  rw [Expr.eval,read]
  simp [Helpers.specified,Counter.apply,Counter.side,Counter.parameter,u64_pattern,intWord_nat,Vive.BitCount.correct]

/-- The selected C expression reads each operand with its actual Core value. -/
def OperandValues (homes : ScalarC.Homes) (get : Lookup) (slots : Slots) (f : Formula) :=
  ∀ x ∈ f.args, ∀ {e v}, homes.arg x = some e → readArg slots x = .ok v → WordVal get e v

/-- Evaluate a word formula from its operand values under the supplied
    mapping from logical slots to physical C objects. -/
theorem formula_eval_of {get : Lookup} (operands : OperandValues homes get slots f)
    (expr : f.targetAt homes = some e) (found : value slots f = .ok a) :
    ∃ t, Eval get e t a.toNat := by
  cases f with
  | word x => exact ⟨.u64,operands x (.head _) expr found⟩
  | zeros side x =>
    obtain ⟨word,got,eq⟩ := Result.bind_ok found
    cases eq
    cases x with
    | lit v =>
      cases got
      cases Option.some.inj expr
      exact ⟨.u64,eval_literal (word_range _)⟩
    | reg i =>
      obtain ⟨_,read,rfl⟩ := Option.map_eq_some'.mp expr
      exact ⟨.u64,zeros side (operands _ (.head _) read got)⟩
  | binary op x y =>
    obtain ⟨_,left,found⟩ := Result.bind_ok found
    obtain ⟨_,right,res⟩ := Result.bind_ok found
    cases res
    obtain ⟨_,lhs,expr⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,rhs,last⟩ := Option.bind_eq_some.mp expr
    cases Option.some.inj last
    exact binary_exact op (operands x (.head _) lhs left)
      (operands y (.tail _ (.head _)) rhs right)
  | select op x y t n =>
    obtain ⟨_,left,got⟩ := Result.bind_ok found
    obtain ⟨_,right,got⟩ := Result.bind_ok got
    obtain ⟨_,u,got⟩ := Result.bind_ok got
    obtain ⟨_,v,got⟩ := Result.bind_ok got
    cases got
    obtain ⟨_,hx,expr⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,hy,expr⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,ht,expr⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,hn,expr⟩ := Option.bind_eq_some.mp expr
    cases Option.some.inj expr
    refine ⟨.u64,selection_eval left right u v ?_ ?_ ?_ ?_⟩
    · exact operands x (by simp [Formula.args]) hx left
    · exact operands y (by simp [Formula.args]) hy right
    · exact operands t (by simp [Formula.args]) ht u
    · exact operands n (by simp [Formula.args]) hn v

theorem formula_eval (live : Aligned w addr store slots) (typed : f.typed w)
    (expr : f.target w = some e) (found : value slots f = .ok a) :
    ∃ t, Eval ((State.mk store temps).lookup addr) e t a.toNat :=
  formula_eval_of (fun x hx {_ _} => arg_value live (typed x hx)) expr found

theorem branch_advance (hit : q.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (left : readArg slots x = .ok a) (right : readArg slots y = .ok b) :
    advance graph policy ⟨q,pc,slots⟩ [] m =
      .ok (.next ⟨q,if cmp.eval a b then yes else no,slots⟩ [] m) := by
  simp [advance,hit,runOp,left,right,bind,Except.bind,pure,Except.pure]

theorem branch_inputs (hit : q.code[pc]? = some (.step (.cmp cmp x y) yes no))
    (ran : advance graph policy ⟨q,pc,slots⟩ [] m = .ok out) :
    ∃ a b, readArg slots x = .ok a ∧ readArg slots y = .ok b := by
  cases left : readArg slots x with
  | error _ => simp [advance,hit,runOp,left,bind,Except.bind] at ran
  | ok a =>
    cases right : readArg slots y with
    | error _ => simp [advance,hit,runOp,left,right,bind,Except.bind] at ran
    | ok b => exact ⟨a,b,rfl,rfl⟩

end ViveProofs.Renderer.Words
