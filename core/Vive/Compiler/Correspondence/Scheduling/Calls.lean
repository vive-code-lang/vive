-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Primitive

/-! Invocation partitions grants and assigns private banks after preflight.
    A return restores those banks and the saved caller. A fault disposes
    the active slots followed by the suspended frames in stack order. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World)

theorem jump {a : Activation} (op : a.frame.proc.code[a.frame.pc]? = some (.jump i)) :
    Scheduler.active p cfg policy a w = .ok (.active {a with frame := {a.frame with pc := i}}, w) := by
  simp [Scheduler.active,Scheduler.advanceFrame,hit op,Machine.advance,op,pure,Except.pure,bind,Except.bind]

private theorem Stack.unwind_eq (s : Stack p scope a b ks ls) (m : Memory) :
    Machine.unwindStack ks m = Machine.unwindStack ls m := by
  induction s generalizing m with
  | nil => rfl
  | push priority _ _ _ ih =>
    simp only [Machine.unwindStack,List.foldl_cons,Machine.Continuation.unwinding,Machine.Frame.unwinding,CheckedProc.prioritiesAt,priority]
    exact ih _

theorem fault (s : Activations p scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some .fault)
    (right : b.frame.proc.code[b.frame.pc]? = some .fault)
    (priority : a.frame.proc.priorityGroupsAt a.frame.pc = b.frame.proc.priorityGroupsAt b.frame.pc) :
    Advance p scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  cases s with
  | @at_ _ _ _ _ ks ls _ _ _ _ _ saved =>
    dsimp only at left right priority
    simp only [Scheduler.active,Scheduler.advanceFrame,hit left,hit right,
      Scheduler.allocation?,Machine.advance,left,right,pure,Except.pure,bind,Except.bind]
    refine ⟨.fault,?_⟩
    change {w with memory := Machine.unwindStack ks _} = {w with memory := Machine.unwindStack ls _}
    simp only [Machine.Frame.unwinding,CheckedProc.prioritiesAt,priority,saved.unwind_eq]

theorem ret (s : Activations p scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some (.ret ok))
    (right : b.frame.proc.code[b.frame.pc]? = some (.ret ok)) :
    Advance p scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  cases s with
  | @at_ _ _ _ _ _ _ _ _ _ callers _ saved =>
    dsimp only at left right
    simp only [Scheduler.active,Scheduler.advanceFrame,hit left,hit right,
      Scheduler.allocation?,Machine.advance,left,right,pure_bind]
    cases saved with
    | nil => exact ⟨.ret,rfl⟩
    | push _ yes no tail =>
      cases callers with
      | nil => rfl
      | cons caller rest =>
        simp only [pure_bind]
        apply Results.shared
        intro held
        cases ok
        · exact ⟨.active (.at_ (no ⟨_,_,left,right⟩) tail),rfl⟩
        · exact ⟨.active (.at_ yes tail),rfl⟩

theorem call (cert : Certificate p q root pace) (s : Activations p cert.scope a b)
    (left : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts args windows) i k))
    (right : b.frame.proc.code[b.frame.pc]? = some (.step (.call name ts args windows) j l))
    (yes : Site p cert.scope a.frame.proc b.frame.proc i j)
    (no : cert.scope.refusal (.call name ts args windows) → Site p cert.scope a.frame.proc b.frame.proc k l)
    (attributes : Call cert.names a.frame.proc b.frame.proc a.frame.pc b.frame.pc (.call name ts args windows)) :
    Advance p cert.scope Eq (Scheduler.active p cfg policy a w) (Scheduler.active q cfg policy b w) := by
  obtain ⟨member,grant,tail,priority⟩ := attributes
  obtain ⟨c,d,x,y,body⟩ := cert.lookup name member
  have cut : Capabilities.callCut a.frame.proc a.frame.pc c.decl = Capabilities.callCut b.frame.proc b.frame.pc d.decl := by
    rw [Capabilities.callCut,Capabilities.callCut,metadata_eq,metadata_eq,grant,body.header.capabilities]
  have tailEq : a.frame.proc.decl.body[a.frame.pc]!.tailCall = b.frame.proc.decl.body[b.frame.pc]!.tailCall := by
    rwa [metadata_eq,metadata_eq]
  cases s with
  | @at_ _ _ _ _ ks ls slots _ _ _ _ saved =>
    dsimp only at left right cut tailEq
    simp only [Scheduler.active,Scheduler.advanceFrame,hit left,hit right,Scheduler.allocation?,
      Machine.advance,left,right,Machine.findProc,x,y,body.header.2.2.1,tailEq,bind_assoc,pure_bind]
    cases prep : prepareCall slots args windows with
    | error _ => rfl
    | ok input =>
      cases input with
      | none =>
        have window : windows.isEmpty = false := by
          cases windows
          · simp [prepare_empty] at prep
          · rfl
        simp only [bind,Except.bind,pure,Except.pure,window,Bool.not_false,beq_self_eq_true,Bool.true_and,if_true]
        exact ⟨.active (.at_ (no (by cases windows <;> first | contradiction | rfl)) saved),rfl⟩
      | some pair =>
        obtain ⟨actual,parents⟩ := pair
        simp only [bind,Except.bind,pure,Except.pure]
        rw [body.header.2.2.1]
        cases leaf : d.decl.nativeLeaf
        · have entered := body.start (body.header.2.2.1.trans leaf)
          simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,Machine.frame,
            Link.entrySlots_eq body.header.1,cut,body.header.locals,List.length_cons]
          have pushed (n : Nat) : (n+1 == n) = false := by simp
          simp only [pushed,Bool.and_false,Bool.false_eq_true,if_false]
          split
          · rfl
          · exact ⟨.active (.at_ entered (.push priority yes (fun r => no (cert.returning x y r)) saved)),rfl⟩
        · rfl

end Vive.Compiler.Correspondence.Scheduling
