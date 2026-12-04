-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Loans.Anchors
import ViveProofs.Renderer.Views.Active
import Vive.Core.Native.ViewC.Group.Routing

/-! A private word loan associates the logical immutable value with the actual captured automatic. Dereferencing either the local or inherited pointer reads that value. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive.Core

open Vive Reference Native
open C.Views (Vars Block)
open Core.Typing (WellTyped)
open FrameOccupancy.Composition
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

theorem atomic (rule : ViewC.Group.loan q vars y op b) : atom op := by
  unfold ViewC.Group.loan at rule
  split at rule <;> first | rfl | contradiction

private theorem loanBound (h : C.Views.loan? vars p = some i) : i < vars.length := by
  have ok := (Option.filter_eq_some.mp h).2
  cases get : vars[i]? with
  | none => simp [get] at ok
  | some v => exact (List.getElem?_eq_some_iff.mp get).1

private theorem survives (slots : List Nat) (state : Storage n m s c homes) :
    Storage n m (slots.foldl (fun a i => a.set! i none) s) c homes := by
  induction slots generalizing s with
  | nil => exact state
  | cons i _ ih => exact ih (state.clear i)

private theorem value (h : Storage n m s c homes) (seen : liveAt s i = .ok (.reference v)) :
    ∃ x home, v = .word x ∧ c[i]? = some (some (.loan home x)) := by
  obtain ⟨u,entry,pair⟩ := h.paired (Workers.live_cell seen) (by intro _; simp)
  cases pair
  exact ⟨_,_,rfl,entry⟩

private theorem read (typed : WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step (.borrow dst src ⟨false,[]⟩) y n)) (ty : (q.decl.slots[src]?).map (·.ty) = some .word) :
    ∃ x, readArg s (.reg src) = .ok x := by
  have req := (Typed.local_operands typed here.position.reached site).2
  have refs := Typed.sources req
  operand_facts at refs
  obtain ⟨v,loc,form⟩ := Option.map_eq_some.mp ty
  have hty : (Typing.env p q.decl notes.plan).ty src = .word := by
    simp [Typing.Env.ty,Typing.Env.slot,Typing.env,loc,form]
  apply (here.physical.retire (.borrow dst src ⟨false,[]⟩)).forget.facts (args := #[]) |>.word
  rw [hty] at refs
  unfold WordOperand
  simp [refs,layout,Typed.data_fits]

private theorem refer (ran : runOp policy s m (.scalar dst (.project src ⟨true,[]⟩)) = .ok effect) :
    ∃ v, liveAt s src = .ok (.reference v) ∧ effect = ⟨true,s.set! dst (some v),m⟩ := by
  obtain ⟨_,ok,end_⟩ := Result.bind_ok ran
  obtain ⟨_,place,got⟩ := Result.bind_ok ok
  obtain ⟨_,root,rest⟩ := Result.bind_ok place
  obtain ⟨v,live,read_⟩ := Result.bind_ok root
  cases v <;> cases read_
  cases rest
  cases got
  cases end_
  exact ⟨_,live,rfl⟩

theorem transfer (typed : WellTyped p root notes) (here : Typed.Active p root notes policy q init pc s)
    (site : q.code[pc]? = some (.step op y n)) (state : Storage vars.length m s c homes) [Named homes vars]
    (pins : Pinned worker label c) (rule : ViewC.Group.loan q vars y op b) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c y n effect homes := by
  unfold ViewC.Group.loan at rule
  split at rule
  · rename_i dst src place a l
    obtain ⟨ty,to_,from_,rfl⟩ := rule
    obtain ⟨x,get⟩ := read typed here site ty
    have hit := state.wideWord from_ get
    obtain ⟨v,live,res⟩ := Result.bind_ok get
    cases v <;> cases res
    simp [runOp,readPlace,readRoot,readFields,live,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨c.set! dst (some (.loan (some src) x)),?_,state.updated (loanBound to_) .loan,.scalar _ _ (by simp)⟩
    simp [Block.eval,C.Views.capture,to_,from_,hit,state.size,loanBound to_,guard]
  · obtain ⟨dst,src,no,rfl⟩ := rule
    obtain ⟨_,live,rfl⟩ := refer ran
    obtain ⟨x,home,rfl,loc⟩ := value state live
    refine assigned state dst (integer ?_)
    simp [Workers.WordVal,Eval,C.Scalar.Expr.eval,C.Views.lookup,no,src,pins.deref loc]
    rfl
  · cases ran
    cases rule
    exact ⟨_,rfl,survives _ state,.refl⟩
  · contradiction

end ViveProofs.Renderer.Views.Loans
