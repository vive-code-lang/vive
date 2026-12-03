-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Words.Algebra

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
  | .binary f x y => do return f.eval (← readArg slots x) (← readArg slots y)

theorem formula_advance (hit : q.code[pc]? = some (.step (f.source dst) yes no)) :
    advance graph policy ⟨q,pc,slots⟩ [] m = (do
      let n ← value slots f
      return .next ⟨q,yes,slots.set! dst (some (.word n))⟩ [] m) := by
  cases f with
  | word x =>
    cases h : readArg slots x <;> simp [advance,hit,Formula.source,runOp,value,h,bind,Except.bind,pure,Except.pure]
  | binary op x y =>
    cases h : readArg slots x <;> cases h' : readArg slots y <;>
      simp [advance,hit,Formula.source,runOp,value,h,h',bind,Except.bind,pure,Except.pure]

theorem formula_eval (live : Aligned w addr store slots) (typed : f.typed w)
    (expr : f.target w = some e) (found : value slots f = .ok a) :
    ∃ t, Eval ((State.mk store temps).lookup addr) e t a.toNat := by
  cases f with
  | word x => exact ⟨.u64,arg_value live (typed x (.head _)) expr found⟩
  | binary op x y =>
    obtain ⟨_,left,found⟩ := Result.bind_ok found
    obtain ⟨_,right,res⟩ := Result.bind_ok found
    cases res
    obtain ⟨_,lhs,expr⟩ := Option.bind_eq_some.mp expr
    obtain ⟨_,rhs,last⟩ := Option.bind_eq_some.mp expr
    exact binary_exact (arg_value live (typed x (.head _)) lhs left)
      (arg_value live (typed y (.tail _ (.head _))) rhs right) last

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
