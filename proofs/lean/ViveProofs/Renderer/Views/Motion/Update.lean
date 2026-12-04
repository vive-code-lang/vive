-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Storage
import ViveProofs.Renderer.Motion.Batch

/-! A checked private declaration or increment reads initialized
    operands and establishes its recorded word equation. Its
    integer-store update is the actual change to the suffix cell. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

open Renderer.Motion (Reserved)
open C.Scalar.Motion (Update)
variable {keys : List Place} {x : Write}

theorem reserve (loc : vars.length ≤ i) : Reserved (store vars s) i := by
  unfold Reserved store
  rw [if_neg (Nat.not_lt.mpr loc)]
  exact ⟨_,rfl⟩

private theorem computed (rule : Update keys (addr vars) n x.action d) (facts : Facts vars n s) :
    ∃ v, x.rhs.eval (get vars s) = some (Words.number v) := by
  generalize he : x.action = op at rule
  cases rule with
  | capture m can =>
    have e : x.rhs = m.expr := (C.Scalar.Action.assign.inj he).2
    rw [e]
    exact Renderer.Motion.total m.safe (Renderer.Motion.values can facts)
  | advance f delta can =>
    have e : x.rhs = .binary .add (.load (.outer f.key)) (C.Scalar.Motion.literal delta) :=
      (C.Scalar.Action.assign.inj he).2
    obtain ⟨v,old,_⟩ := (facts.saved _ can.1).value
    exact ⟨v + delta,by rw [e]; exact Renderer.Motion.sum old delta⟩

private def report : C.Scalar.Continuation := fun st => some ⟨"",st.store⟩

theorem updated (rule : Update keys (addr vars) n x.action d) (facts : Facts vars n s)
    (aux : ∀ k ∈ keys, vars.length ≤ addr vars k) (contained : x.key ∈ keys)
    (bound : addr vars x.key < s.size) :
    ∃ v, let out := s.set! (addr vars x.key) (some (.word v))
      x.apply vars s = some out ∧ Facts vars d out := by
  let view : C.Scalar.Scoped.View := ⟨addr vars,addr vars,fun i => i < vars.length⟩
  have hidden : Renderer.Motion.Hidden view keys := fun k h => decide_eq_false (Nat.not_lt.mpr (aux k h))
  have space : Renderer.Motion.Space keys (addr vars) (store vars s) := fun k h => reserve (aux k h)
  obtain ⟨t,_,after_,effect⟩ := Renderer.Motion.update (view:=view) rule hidden ⟨space,facts⟩
  obtain ⟨v,got⟩ := computed rule facts
  have eq : C.Scalar.put (store vars s) (addr vars x.key) (scalar v) = t := by
    have hit := effect report
    dsimp only [view] at hit
    rw [Write.action,C.Scalar.Action.exec] at hit
    change ((x.rhs.eval (get vars s)).bind _) = _ at hit
    rw [got,Option.some_bind] at hit
    obtain ⟨_,reserved⟩ := space _ contained
    change (((C.Scalar.State.enter [] (store vars s)).write (addr vars) (.outer x.key) v.toNat).bind _) = _ at hit
    rw [Renderer.Motion.wrote reserved,Option.some_bind] at hit
    exact (C.Scalar.Exit.mk.inj (Option.some.inj hit)).2
  refine ⟨v,?_,?_⟩
  · have ok : C.Views.value (C.Views.Motion.load vars s) x.rhs = some v := by
      change (x.rhs.eval (get vars s)).map _ = _
      simp [got,toWord_number]
    simp [Write.apply,ok,bound,guard]
  · rw [Facts,assigned bound,eq]
    exact after_.2

end ViveProofs.Renderer.Views.Motion
