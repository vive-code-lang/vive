-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Shape
import Vive.Core.Reference.Machine

/-!
# An entry preflight as a path in the selected worker

Preflight can jump, copy a word to a private local, compute a biased key
there and compare words. Its trace records the comparison and both raw
operands. Every internal step preserves memory and the complete formal
frame. Composing the path with arbitrary continuation fuel recovers the
actual Reference execution.
-/
namespace Vive.Compiler.ValueABI
open Vive.Core Reference

structure Event where
  cmp : IR.Cmp
  left : UInt64
  right : UInt64
  deriving Repr, DecidableEq

def Test.event (t : Test) (w : Words) : Event :=
  ⟨t.op, t.a.get w, t.b.get w⟩

def Plan.events (w : Words) : Plan → List Event
  | .skip => []
  | .require t => [t.event w]
  | .both a b => a.events w ++ if a.run w then b.events w else []
  | .select t a b => t.event w :: if t.run w then a.events w else b.events w

structure Point where
  pc : Nat
  slots : Slots

def Point.frame (q : CheckedProc) (s : Point) : Machine.Frame := ⟨q,s.pc,s.slots⟩

inductive Step (q : CheckedProc) : Point → List Event → Point → Prop
  | jump (atPC : q.code[pc]? = some (.jump j)) :
      Step q ⟨pc,s⟩ [] ⟨j,s⟩
  | copy (atPC : q.code[pc]? = some (.step (.set dst a) y n))
      (local_ : q.decl.args.length ≤ dst) (read : readArg s a = .ok val) :
      Step q ⟨pc,s⟩ [] ⟨y,s.set! dst (some (.word val))⟩
  | xor (atPC : q.code[pc]? = some (.step (.bin .xor dst a b) y n))
      (local_ : q.decl.args.length ≤ dst) (left : readArg s a = .ok val) (right : readArg s b = .ok sign) :
      Step q ⟨pc,s⟩ [] ⟨y,s.set! dst (some (.word (val ^^^ sign)))⟩
  | test (atPC : q.code[pc]? = some (.step (.cmp cmp a b) y n))
      (left : readArg s a = .ok u) (right : readArg s b = .ok v) :
      Step q ⟨pc,s⟩ [⟨cmp,u,v⟩] ⟨if cmp.eval u v then y else n,s⟩

theorem Step.advance (s : Step q start es next) :
    Machine.advance p policy (start.frame q) stack m = .ok (.next (next.frame q) stack m) := by
  cases s with
  | jump site => simp [Point.frame,Machine.advance,site,pure,Except.pure]
  | copy site _ read =>
    simp [Point.frame,Machine.advance,site,runOp,read,bind,Except.bind,pure,Except.pure]
  | xor site _ left right =>
    simp [Point.frame,Machine.advance,site,runOp,IR.Bin.eval,left,right,bind,Except.bind,pure,Except.pure]
  | test site left right =>
    simp [Point.frame,Machine.advance,site,runOp,left,right,bind,Except.bind,pure,Except.pure]

theorem Step.formal (s : Step q start es next) (public_ : i < q.decl.args.length) :
    next.slots[i]? = start.slots[i]? := by
  cases s with
  | jump | test => rfl
  | copy _ priv _ | xor _ priv _ _ =>
    apply Array.getElem?_setIfInBounds_ne
    omega

inductive Path (q : CheckedProc) : Point → List Event → Point → Prop
  | refl : Path q p [] p
  | cons (first : Step q p es s) (rest : Path q s fs t) : Path q p (es++fs) t

theorem Path.one (s : Step q start es next) : Path q start es next := by
  simpa only [List.append_nil] using (Path.cons s .refl)

theorem Path.append (l : Path q start es mid) (r : Path q mid fs next) :
    Path q start (es++fs) next := by
  induction l with
  | refl => exact r
  | cons step _ ih => rw [List.append_assoc]; exact .cons step (ih r)

theorem Path.formal (p : Path q first es next) (public_ : i < q.decl.args.length) :
    next.slots[i]? = first.slots[i]? := by
  induction p with
  | refl => rfl
  | cons step _ ih => exact ih.trans (step.formal public_)

theorem Path.exec (route : Path q start es next) :
    ∃ cost, ∀ p policy stack m fuel,
      Machine.exec p policy (fuel+cost) (start.frame q) stack m =
        Machine.exec p policy fuel (next.frame q) stack m := by
  induction route with
  | refl => exact ⟨0, fun _ _ _ _ _ => rfl⟩
  | cons first _ ih =>
    obtain ⟨n, later⟩ := ih
    refine ⟨n+1, fun p policy stack m fuel => ?_⟩
    rw [← Nat.add_assoc, Machine.exec, first.advance]
    exact later p policy stack m fuel

theorem Path.refused (path : Path q start es next) (no : q.code[next.pc]? = some (.ret false)) :
    ∃ cost, ∀ graph policy m fuel,
      Machine.exec graph policy (fuel+cost) (start.frame q) [] m = .ok (.returned false next.slots,m) := by
  obtain ⟨n, ran⟩ := path.exec
  refine ⟨1+n, fun graph policy m fuel => ?_⟩
  rw [← Nat.add_assoc, ran, Machine.exec]
  simp [Machine.advance,Point.frame,no,pure,Except.pure,bind,Except.bind]

end Vive.Compiler.ValueABI
