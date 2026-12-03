-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Facts
import ViveProofs.Renderer.Words.Step

/-! Match the decided edge or casted mask on the actual Reference
    history. Both operations preserve the shared byte heap. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views (Vars Block)
variable {vars : Vars} {pc : Nat} {s : Slots} {c : C.Views.Slots} {m : Memory}

private theorem operand (ok : (homes vars).arg a = some e) : ViewC.reads vars a e := by
  cases a with
  | lit n => cases ok; exact ⟨rfl,rfl⟩
  | reg i =>
    obtain ⟨p,pos,eq⟩ := Option.bind_eq_some.mp ok
    have valid := (Option.filter_eq_some.mp pos).2
    cases eq
    exact eq_of_beq valid

private theorem converted {get : C.Scalar.Lookup} {x : UInt64} (term : Eval get e t x.toNat) :
    C.Views.value get e = some x := by
  rw [C.Views.value,term]
  simp [C.Views.toWord,Workers.word_cast]

private theorem decided {bounds : ScalarC.Workers.Bounds q} (valid : edge bounds pc cmp a b y n = some d)
    (history : Analysis.Visit (RawStep q policy) start pc s)
    (lhs : readArg s a = .ok x) (rhs : readArg s b = .ok v) : (if cmp.eval x v then y else n) = d := by
  cases get : ScalarC.Workers.decided bounds pc cmp a b y n with
  | some dest =>
    simp [edge,get] at valid
    rw [←valid]
    exact Words.decided_edge bounds history get lhs rhs
  | none =>
    simp only [edge,get] at valid
    obtain ⟨flag,found,eq⟩ := Option.map_eq_some'.mp valid
    rwa [StoredWord.Threshold.decides found history lhs rhs]

theorem scalarAtom (h : ViewC.Group.Scalar q pc vars (.step op y n) b) : atom op := by cases h <;> rfl

theorem scalar (state : Storage vars.length m s c) (rule : ViewC.Group.Scalar q pc vars (.step op yes no) b)
    (history : Reference.History p policy q start pc s) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c yes no effect := by
  have seen := history.toRaw
  cases rule with
  | known plan valid =>
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨y,right,e⟩ := Result.bind_ok rest
    cases e
    have found := decided valid seen left right
    exact ⟨c,by simp [Block.eval,found],state,.refl⟩
  | masked eq bind_ =>
    obtain ⟨x,left,rest⟩ := Result.bind_ok ran
    obtain ⟨y,right,e⟩ := Result.bind_ok rest
    cases e
    have term := Words.Narrow.mask_eval_of (get := C.Views.lookup vars c) (slots := s) (result := x &&& y)
      (fun _ _ _ _ read val => ⟨.u64,state.arg val (operand read)⟩) eq
      (by simp [Words.value,left,right,IR.Bin.eval,bind,Except.bind,pure,Except.pure])
    apply assigned state bind_
    exact converted term

end ViveProofs.Renderer.Views.Group
