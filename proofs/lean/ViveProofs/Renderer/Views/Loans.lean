-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Loans.Anchors
import ViveProofs.Renderer.Views.Loans.Window
import Vive.Core.Native.ViewC.Group.Routing

/-! A private word loan associates the logical immutable value with the actual captured automatic. Dereferencing either the local or inherited pointer reads that value. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive.Core

open Vive Reference Native
open C.Views (Vars Block)
open Core.Typing (WellTyped)
open FrameOccupancy.Composition
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

theorem atomic (rule : ViewC.Group.loan q vars y n op b) : atom op := by
  unfold ViewC.Group.loan at rule
  split at rule <;> first | rfl | contradiction

private theorem loanBound (h : C.Views.loan? vars p = some i) : i < vars.length :=
  index_bound (Option.filter_eq_some.mp h).1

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
    (pins : Pinned worker label c) (rule : ViewC.Group.loan q vars y n op b) (ran : runOp policy s m op = .ok effect) :
    Follows b vars m c y n effect homes := by
  unfold ViewC.Group.loan at rule
  split at rule
  · rename_i dst src place a l
    obtain ⟨ty,to_,from_,rfl⟩ := rule
    obtain ⟨x,get⟩ := readWordUse typed here site (src := src) (role := .address) (by operand_facts at ⊢) rfl (by
      obtain ⟨v,loc,form⟩ := Option.map_eq_some.mp ty
      simp [loc,form,ViewC.wideInteger,Ty.intDomain?])
    have hit := state.wideWord from_ get
    obtain ⟨v,live,res⟩ := Result.bind_ok get
    cases v <;> cases res
    simp [runOp,readPlace,readRoot,readFields,live,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    refine ⟨c.set! dst (some (.loan (some src) x)),?_,state.updated (loanBound to_) .loan,.scalar _ _ (by simp)⟩
    simp [Block.eval,C.Views.capture,to_,from_,hit,state.physical_bound (loanBound to_),guard]
  · obtain ⟨dst,src,no,rfl⟩ := rule
    obtain ⟨_,live,rfl⟩ := refer ran
    obtain ⟨x,home,rfl,loc⟩ := value state live
    refine assigned state dst (integer ?_)
    obtain ⟨num,other⟩ := Option.or_eq_none.mp (Option.or_eq_orElse.trans no)
    obtain ⟨flag,fixed⟩ := Option.or_eq_none.mp (Option.or_eq_orElse.trans other)
    simp [Workers.WordVal,Eval,C.Scalar.Expr.eval,C.Views.lookup,num,flag,fixed,src,pins.deref loc]
    rfl
  · rename_i dst src b yes no
    obtain ⟨rfl,full,kind,loan⟩ := rule
    cases hit : q.decl.slots[src]? <;> simp only [hit,Option.any_none,Option.any_some,Bool.false_eq_true] at kind
    obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases done
    have shape := (here.physical.slot src).typed _ (liveAt_iff.mp read)
    have bytes : ((Typing.env p q.decl notes.plan).ty src).octetCarrier.isByteView := by
      simpa [Typing.Env.ty,Typing.Env.slot,Typing.env,hit] using kind
    rw [Typed.octet_layout bytes] at shape
    cases shape
    exact whole state loan full (readByteView_iff.mpr (liveAt_iff.mp read))
  · obtain ⟨rfl,rfl,window⟩ := rule
    exact openWindow state window ran
  · cases ran
    cases rule
    exact ⟨_,rfl,survives _ state,.refl⟩
  · contradiction

end ViveProofs.Renderer.Views.Loans
