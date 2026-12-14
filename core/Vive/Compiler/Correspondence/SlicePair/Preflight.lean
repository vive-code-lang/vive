-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Reader
import Vive.Compiler.Correspondence.ResidentEdit.Trace

/-! The preflight follows a finite path of actual local instructions.
    It reaches the release path on a refused request, and the handler call
    with exact children on an admitted one. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library
open ResidentEdit (Point Direct)
variable {k : Kind} {n : Nat} {q : CheckedProc} {name : String}

def point (n : Nat) (x : Input) (y : Answer) (pc : Nat) (s : Template) := Point.mk pc ((world n ⟨x,y⟩).slots s) x.mem
def first (k : Kind) (n : Nat) (x : Input) (q : CheckedProc) := Point.mk 0 (entrySlots q (x.args k n)) x.mem

inductive Boundary (drops : List Nat) (k : Kind) (n : Nat) (name : String) (q : CheckedProc) (pc : Nat) (s : Template) : Bool → Prop where
  | refused (exit_ : ResidentEdit.Refuse q pc drops) (fields : Prefix (k.row n false) s) : Boundary drops k n name q pc s false
  | issued (site : Site k n name q pc s) : Boundary drops k n name q pc s true

theorem Code.arrives (code : Code drops k n name q tree pc s) (x : Input) :
    ∃ stop out, Boundary drops k n name q stop out (tree.accepts x) ∧ ∃ count, ∀ y,
      Direct q x.policy count (point n x y pc s) (point n x y stop out) := by
  induction code with
  | passed call => exact ⟨_,_,.issued call,0,fun _ => .nil⟩
  | refused at_ hold => exact ⟨_,_,.refused at_ hold,0,fun _ => .nil⟩
  | jump op _ ih =>
    obtain ⟨t,out,here,steps,prev⟩ := ih
    exact ⟨t,out,here,steps+1,fun y => .jump op (prev y)⟩
  | step hit raw _ ih =>
    obtain ⟨t,out,here,steps,prev⟩ := ih
    exact ⟨t,out,here,steps+1,fun y => .step hit (raw.sound ⟨x,y⟩) (prev y)⟩
  | @test pc lhs rhs y z s a b l r entry I J _ _ left right =>
    by_cases h : a.value x ≤ b.value x
    · obtain ⟨t,out,here,steps,prev⟩ := left
      refine ⟨t,out,by simpa [Guard.accepts,h] using here,steps+1,?_⟩
      intro rep
      exact .step entry (compared (⟨x,rep⟩ : Given) I J) (by simpa only [decide_eq_true h,↓reduceIte] using prev rep)
    · obtain ⟨t,out,here,steps,prev⟩ := right
      refine ⟨t,out,by simpa [Guard.accepts,h] using here,steps+1,?_⟩
      intro rep
      exact .step entry (compared (⟨x,rep⟩ : Given) I J) (by simpa only [decide_eq_false h,Bool.false_eq_true,↓reduceIte] using prev rep)

structure Paused (k : Kind) (n : Nat) (q : CheckedProc) (x : Input) where
  pc : Nat
  slots : Template
  count : Nat
  run : ∀ y, Direct q x.policy count (first k n x q) (point n x y pc slots)

def empty : Answer := ⟨none,fun _ => none⟩
def Paused.frame (t : Paused k n q x) := (point n x empty t.pc t.slots).frame q

theorem Paused.agrees (t : Paused k n q x) (y : Answer) :
    (point n x y t.pc t.slots).frame q = t.frame := congrArg (Point.frame · q) ((t.run y).unique (t.run empty))

theorem Worker.arrives (w : Worker k n p q) (x : Input) :
    ∃ t : Paused k n q x, Boundary (releases w.handler k n) k n w.name q t.pc t.slots (k.guards.accepts x) := by
  obtain ⟨t,s,done,count,run⟩ := w.tree.arrives x
  refine ⟨⟨t,s,count,?_⟩,done⟩
  intro y
  have init_ : point n x y 0 (start k n q) = first k n x q := by
    unfold point first start
    rw [Adapter.Env.enter _ _ w.locals,Given.input]
  rw [←init_]
  exact run y

structure Grant (w : Worker k n p q) (x : Input) extends Paused k n q x where
  site : Site k n w.name q toPaused.pc toPaused.slots

structure Refused (w : Worker k n p q) (x : Input) extends Paused k n q x where
  done : ResidentEdit.Refuse q toPaused.pc (releases w.handler k n)
  same : Prefix (k.row n false) toPaused.slots

theorem Worker.grants (w : Worker k n p q) (x : Input) (ready : k = .ranges ∨ x.valid k) : Nonempty (Grant w x) := by
  obtain ⟨t,done⟩ := w.arrives x
  rw [(Kind.accepts k x).mpr ready] at done
  cases done with | issued site => exact ⟨t,site⟩

theorem Worker.refuses (w : Worker k n p q) (x : Input) (checked : k ≠ .ranges) (miss : ¬ x.valid k) : Nonempty (Refused w x) := by
  obtain ⟨t,done⟩ := w.arrives x
  have bad := Bool.eq_false_iff.mpr (fun valid => ((Kind.accepts k x).mp valid).elim checked miss)
  rw [bad] at done
  cases done with | refused ret args => exact ⟨t,ret,args⟩

end Vive.Compiler.Correspondence.SlicePair
