-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Program

namespace Vive.C.Objects
/-- An object-relative address. A subscript refers to an enclosing
    loop by nesting level, independently of its source identifier. -/
inductive Position where
  | root
  | member (base : Position) (offset : Nat)
  | item (base : Position) (level stride : Nat)
  deriving Repr, DecidableEq

def Position.eval (indices : List Nat) : Position → Nat
  | .root => 0
  | .member p k => p.eval indices + k
  | .item p i n => p.eval indices + indices[i]?.getD 0 * n

def Position.depth : Position → Nat
  | .root => 0
  | .member p _ => p.depth
  | .item p i _ => max p.depth (i+1)

theorem Position.stable (p : Position) (bound : p.depth ≤ xs.length) : p.eval (xs ++ ys) = p.eval xs := by
  induction p with
  | root => rfl
  | member p off ih => rw [eval,eval,ih bound]
  | item p i n ih =>
    simp only [depth, Nat.max_le] at bound
    rw [eval,eval,ih bound.1, List.getElem?_append_left (by omega)]

/-- A finite program over byte spans. Compilation compares symbolic
    programs while retaining loops, including their exact bounds. -/
inductive Script (α : Type) where
  | done
  | step (position : Position) (action : α) (tail : Script α)
  | loop (count : Nat) (body tail : Script α)
  deriving Repr, DecidableEq

namespace Script

def plus : Script α → Script α → Script α
  | .done,ys => ys
  | .step p a xs,ys => .step p a (plus xs ys)
  | .loop n body xs,ys => .loop n body (plus xs ys)

def at_ (pos : Position) (actions : List α) := actions.foldr (.step pos) (done : Script α)

def repeat_ (n : Nat) : Script α → Script α
  | .done => .done
  | body => .loop n body .done

def many (xs : List β) (f : β → Script α) := xs.foldr (fun x tail => (f x).plus tail) done

def run (env : List Nat) : Script α → List (Nat × α)
  | .done => []
  | .step p a next => (p.eval env,a) :: next.run env
  | .loop n body next => (List.range n).flatMap (fun i => body.run (env ++ [i])) ++ next.run env

@[simp] theorem run_plus (a b : Script α) : (a.plus b).run env = a.run env ++ b.run env := by
  induction a <;> simp [plus, run, *]

theorem run_at (xs : List α) : (at_ pos xs).run env = xs.map (pos.eval env,·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [at_,run] using ih

theorem run_repeat (s : Script α) : (repeat_ n s).run env = (List.range n).flatMap fun i => s.run (env ++ [i]) := by
  cases s <;> simp [repeat_,run]

theorem run_many (xs : List β) (f : β → Script α) : (many xs f).run env = xs.flatMap (fun x => (f x).run env) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [many] using congrArg ((f x).run env ++ ·) ih

end Script

end Vive.C.Objects
