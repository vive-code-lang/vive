-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Mode

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

structure Arm where
  i : Nat
  tape : Tape
  n : Nat

def active (v : Arena) (i : Nat) (c : Tape) : Arm := ⟨i,c,count_ v i⟩
def startSide (v : Arena) (on_ : Bool) (c : Tape) : Arm := ⟨Side.Open.at_ v on_,c,v.n⟩
abbrev Arm.value (v : Arena) (s : Arm) := Side.value v s.i s.tape
def Arm.Valid (s : Arm) (v : Arena) := Prepared v 0 s.tape s.i ∧ s.n ≤ v.n
def Arm.counted (s : Arm) (v : Arena) := s.n = count_ v s.i
theorem Arm.good {i : Nat} (h : Prepared v 0 s i) : (active v i s).Valid v := ⟨h,Nat.sub_le _ _⟩
theorem Arm.asActive (h : a.counted v) : a = active v a.i a.tape := by
  cases a with
  | mk i s n => change n=count_ v i at h;subst n;rfl

structure State where
  mode : Mode
  a : Arm
  b : Arm

def State.value (t : Trees) (c : State) := Value.record
  [c.a.value t.a,c.b.value t.b,.word c.mode.word,.word c.a.n.toUInt64,.word c.b.n.toUInt64]
abbrev State.report (t : Trees) (c : State) := c.mode.contents t c.a.i c.b.i
def State.same (c d : State) := c.a.tape.path.Same d.a.tape.path ∧ c.b.tape.path.Same d.b.tape.path
theorem State.refl (c : State) : c.same c := ⟨.refl _,.refl _⟩

def extra (t : Trees) (c : State) := match c.mode with
  | .probe false => t.a.n ≤ c.b.n
  | .skip _ => c.a.i < t.a.n
  | .edge _ => 0 < t.a.n
  | _ => True

structure Good (t : Trees) (c : State) : Prop where
  ca : c.a.Valid t.a
  cb : c.b.Valid t.b
  left : c.mode.leftOn → c.a.counted t.a
  right : c.mode.rightOn → c.b.counted t.b
  aux : extra t c

def initial (t : Trees) (plan : Mode) (a b : Tape) : State :=
  ⟨plan,startSide t.a plan.leftOn a,startSide t.b plan.rightOn b⟩

private theorem counts (v : Arena) (s : Tape) (b : Bool) : b → (startSide v b s).counted v := by
  intro yes
  rw [yes]; rfl

theorem initialGood (h : Plan t k plan) (ca : Prepared t.a 0 a (Side.Open.at_ t.a plan.leftOn))
    (cb : Prepared t.b 0 b (Side.Open.at_ t.b plan.rightOn)) : Good t (initial t plan a b) := by
  refine ⟨⟨ca,Nat.le_refl _⟩,⟨cb,Nat.le_refl _⟩,counts _ _ _,counts _ _ _,?_⟩
  cases h with
  | edge last info =>
    have bound := info.1
    change 0 < t.a.n
    omega
  | skip last info =>
    have bound := info.1
    change 0 < t.a.n
    omega
  | leftMissing sm => exact Nat.le_trans sm (Nat.div_le_self _ _)
  | _ => exact True.intro

theorem Good.done (ha : a.Valid t.a) (hb : b.Valid t.b) : Good t ⟨.done,a,b⟩ :=
  ⟨ha,hb,by simp [Mode.leftOn],by simp [Mode.rightOn],True.intro⟩

structure Update (t : Trees) (c d : State) (out : Option Origin) : Prop where
  valid : Good t d
  same : c.same d
  response : Effect t (c.report t) (d.report t) out
  spent : out = none → d.mode = .done

def args (t : Trees) (src : State) (result : Option Value) :=
  #[Shared.loan t.a,Shared.loan t.b,some (src.value t),result]


end Algebra

end ViveProofs.Libraries.BTree
