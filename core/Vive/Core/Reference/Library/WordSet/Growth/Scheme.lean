-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Growth.Step
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Successive widths at least double. After j rounds the
    current size (or one for initial zero) is at least 2^j,
    so the number of loop visits has a word-size bound. -/
namespace Vive.Core.Reference.Library.WordSet.Growth

open Adapter
structure Cursor where
  x : Input
  round : Nat
  low : 2^round ≤ max 1 x.cap
def first (x : Input) : Cursor := ⟨x,0,Nat.le_max_left ..⟩
theorem small (c : Cursor) : c.round<64 := by
  have low := c.low
  have fit := cap_fit c.x.valid
  by_cases e : 64 ≤ c.round
  · have gt := Nat.pow_le_pow_of_le (show 1<2 by decide) e
    omega
  · omega
def Cursor.next (c : Cursor) (h : possible false c.x.cap) : Cursor :=
  ⟨c.x.next h,c.round+1,by
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_right _ c.low) (enough false c.x.cap)) (Nat.le_max_right ..)⟩

inductive Phase where | enter | done | more (ok : Bool) deriving DecidableEq
def phases : List Phase := [.enter,.done,.more true,.more false]
theorem covers (k : Phase) : k∈phases := by cases k <;> simp [phases]
def cond (c : Cursor) : Phase → Prop
  | .enter => True
  | .done => c.x.need.toNat ≤ c.x.cap
  | .more b => c.x.cap < c.x.need.toNat ∧ decide (possible false c.x.cap) = b
abbrev Group (k : Phase) := {c : Cursor // cond c k}
def node (c : Cursor) : Sigma Group :=
  if h : c.x.need.toNat ≤ c.x.cap then ⟨.done,c,h⟩ else ⟨.more _,c,Nat.lt_of_not_ge h,rfl⟩
def entered (x : Input) : Sigma Group := ⟨.enter,first x,True.intro⟩
inductive Mark where | cap | need | next deriving DecidableEq
abbrev Slot := Symbol Mark Unit
abbrev Frame := Template Mark Unit
def reg (n : Mark) : Slot := .word (.ref n)
def one : Slot := .word (.lit 1)
def values (c : Cursor) : Env Mark Unit where
  scalar
    | .cap => c.x.cap.toUInt64 | .need => c.x.need | .next => (size false c.x.cap).toUInt64
  object _ := .word 0
  memory _ := c.x.mem
  policy := c.x.policy
def env (k : Phase) (x : Group k) := values x.val
def mid (s : Mark) : Flow.Site Frame Nat := ⟨1,#[reg s,reg .need,one],0⟩
def args_ : Frame := #[reg .cap,reg .need]
def site : Phase → Flow.Site Frame Nat | .enter => ⟨0,args_.enter 1,0⟩ | _ => mid .cap
def dst : Phase → Flow.Target Frame Nat
  | .enter => .more (mid .cap)
  | .done => .done ⟨true,args_,0⟩
  | .more false => .done ⟨false,args_,0⟩
  | .more true => .more (mid .next)
def out (x : Input) : Flow.End Slots Memory := ⟨x.width.ok,args x.width.value x.need,x.mem⟩
def scheme : Flow.Scheme Group Mark Unit where
  world := env
  site := site
  result _ x := out x.val.x
  potential k x := (64-x.val.round)+(if k=.enter then 1 else 0)
  target := dst

private theorem policy (c : Cursor) : scheme.invariant.policy (node c) = c.x.policy := by unfold node; split <;> rfl
private theorem result (c : Cursor) : scheme.invariant.result (node c) = out c.x := by unfold node; split <;> rfl
private theorem state (c : Cursor) : scheme.invariant.state (node c) = (mid .cap).eval (values c) := by unfold node; split <;> rfl
private theorem cost (c : Cursor) : scheme.invariant.potential (node c) = 64-c.round := by unfold node; split <;> rfl

theorem entered_ (k : Phase) (x : Group k) : 1 ≤ scheme.invariant.potential ⟨k,x⟩ := by
  change 1 ≤ 64-x.val.round+_; have := small x.val; omega
theorem good : scheme.sound := by
  intro k x
  let c := x.val
  cases k with
  | enter =>
    refine ⟨node c,policy c,result c,state c,?_⟩
    rw [cost]; change 1+(64-c.round) ≤ 64-c.round+1; omega
  | done =>
    refine ⟨?_,entered_ _ x⟩
    change out c.x = _
    have fits : c.x.need.toNat ≤ c.x.cap := x.property
    rw [out,Input.width,choose,if_pos fits]; rfl
  | more b =>
    have n : ¬c.x.need.toNat ≤ c.x.cap := Nat.not_le.mpr x.property.1
    have d : decide (possible false c.x.cap)=b := x.property.2
    cases b
    · refine ⟨?_,entered_ _ x⟩
      change out c.x = _
      rw [out,Input.width,choose,if_neg n,if_neg (of_decide_eq_false d)]; rfl
    · let j := c.next (of_decide_eq_true d)
      have eq : c.x.width=j.x.width := by rw [Input.width,choose,if_neg n,if_pos (of_decide_eq_true d)]; rfl
      refine ⟨node j,policy j,?_,state j,?_⟩
      · rw [result]; change out j.x=out c.x; unfold out; rw [eq]; rfl
      · rw [cost]; change 1+(64-(c.round+1)) ≤ 64-c.round; have := small c; omega

end Vive.Core.Reference.Library.WordSet.Growth
