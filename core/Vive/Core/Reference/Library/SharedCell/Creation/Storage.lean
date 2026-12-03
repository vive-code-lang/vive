-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Reader

/-! Split the actual one-slot allocation into the admitted and denied
    cases. Symbolic execution follows the appropriate branch of the
    selected initializer using its physical memory request. -/
namespace Vive.Core.Reference.Library.SharedCell.Creation

open Adapter

abbrev Stage (allow : Bool) := {s : Sample // (Reference.request s.policy s.initial 1).1 = allow}

def scope (allow : Bool) := fun s : Stage allow => world s.val

private theorem alloc (arg : readArg s a = .ok 1) :
    runOp policy s mem (.init i a) =
      let (ok,m) := Reference.request policy mem 1
      .ok ⟨ok,if ok then s.set! i (some empty) else s,m⟩ := by
  cases h : Reference.request policy mem 1 with
  | mk ok m =>
    cases ok <;> simp [runOp,arg,h,empty,bind,Except.bind,pure,Except.pure]

private def allocation (allow : Bool) (i : Nat) (s : Cells) (arg : Arg) (m : Nat)
    (known : s.number? arg = some (.lit 1)) (first : m = 2) : Adapter.Effect (scope allow) (.init i arg) s m where
  ok := allow
  out := if allow then s.set! i (atom .empty) else s
  final := 3
  sound := by
    intro x
    have h : readArg ((scope allow x).slots s) arg = .ok 1 := Env.arg _ known
    rw [first]
    dsimp only
    rw [alloc h]
    have issued : (Reference.request (scope allow x).policy ((scope allow x).memory 2) 1).1 = allow := x.property
    dsimp only
    rw [issued]
    cases allow <;> simp only [Bool.false_eq_true,↓reduceIte, Env.put] <;> rfl

def reader (allow : Bool) (p : Checked) : Reader (scope allow) p where
  primitive op s m := match op with
    | .init dst arg =>
      if h : s.number? arg = some (.lit 1) ∧ m = 2 then some (allocation allow dst s arg m h.1 h.2) else none
    | other => do
      let a ← primitive other s m
      return ⟨a.ok,a.out,a.final,fun x => a.sound x.val⟩

end Vive.Core.Reference.Library.SharedCell.Creation
