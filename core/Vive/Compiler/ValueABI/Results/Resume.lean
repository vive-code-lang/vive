-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Actuals
import Vive.Compiler.ValueABI.Results.Join
import Vive.Core.Reference.WorkerExecution

/-!
# Resuming a value caller

On success the caller recovers all the callee's return words. Give
them fresh symbolic identities and retain their joint predicate. This
keeps tags, active domains and padding correlated across later copies.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine SlotTransfer
variable {entry : Plan} {s : Bindings entry} {args : List Nat}

def reserve (s : Bindings entry) : List Nat → Bindings entry
  | [] => s
  | i::xs => reserve (s.fresh i) xs

theorem reserved (h : Covers s slots) (values : Filled slots xs) : Covers (reserve s xs) slots := by
  induction xs generalizing s with
  | nil => exact h
  | cons i xs ih =>
    obtain ⟨_,before⟩ := h
    obtain ⟨v,got⟩ := values i (.head _)
    obtain ⟨z,added,_⟩ := before.fresh (i := i) v
    rw [unchanged got] at added
    exact ih ⟨z,added⟩ (fun j mem => values j (.tail i mem))

def resume? (s : Bindings entry) (args : List Nat) (schema : Schema) : Option (Bindings entry) :=
  let n := schema.inputs.width
  let b := reserve (s.park args) (args.drop n)
  (subst (gatherArgs b.homes args) n (schema.output.plan 0)).map b.require

theorem resumed (h : Known s slots w) (call : Invocation args schema.inputs.width schema.output.width s.homes.size)
    (complete : resume? s args schema = some next)
    (enc : Encoded schema.output out schema.inputs.width) : Covers next (restored slots args out) := by
  obtain ⟨post,plan,rfl⟩ := Option.map_eq_some'.mp complete
  rw [h.env.size] at call
  have ready := receivedWords call enc
  obtain ⟨z,k⟩ := reserved ⟨w,h.park args out⟩ ready
  refine ⟨z,k.require ?_⟩
  rw [subst_sound (projected k.env (by simpa [k.env.size] using call.inside)) plan]
  exact (returned call enc).pass schema.result

/-- A successful execution that starts under a saved caller returns
to that caller with strictly less fuel. -/
private theorem under_caller (run : exec g pol fuel f (localStack ++ [continuation]) m =
    .ok (.returned status slots,final)) :
    ∃ ok out j mid, j < fuel ∧ exec g pol fuel f localStack m = .ok (.returned ok out,mid) ∧
      exec g pol j (ParallelReturn.resumeCaller continuation ok out) [] mid = .ok (.returned status slots,final) := by
  induction fuel generalizing f localStack m with
  | zero => cases run
  | succ fuel ih =>
    have next := ParallelReturn.advance_with_caller g pol f localStack m continuation []
    cases step : advance g pol f localStack m with
    | error e => simp [exec,next,step,bind,Except.map,Except.bind] at run
    | ok r =>
      rw [step] at next
      cases r with
      | stop reason after =>
        cases reason with
        | fault _ => simp [exec,next,ParallelReturn.withCaller,Except.map,bind,Except.bind,pure,Except.pure] at run
        | returned b out =>
          refine ⟨b,out,fuel,after,Nat.lt_succ_self _,?_,?_⟩
          · simp [exec,step,bind,Except.bind,pure,Except.pure]
          · simpa [exec,next,ParallelReturn.withCaller,Except.map,bind,Except.bind] using run
      | next f' ks mem =>
        have later : exec g pol fuel f' (ks ++ [continuation]) mem = .ok (.returned status slots,final) := by
          simpa [exec,next,ParallelReturn.withCaller,Except.map,bind,Except.bind] using run
        obtain ⟨b,out,j,mid,less,done,rest⟩ := ih later
        exact ⟨b,out,j,mid,Nat.lt_succ_of_lt less,by simpa [exec,step,bind,Except.bind] using done,rest⟩

private def saved (caller : Frame) (args : List Nat) (yes no : Nat) : Continuation :=
  ⟨{caller with slots := moveArgs caller.slots args},args,[],yes,no⟩

/-- Split the actual successful machine execution into the invocation
and the resumed caller. Refusing callees can also reach a caller's
success; they resume at its failure successor. -/
theorem split_call (site : caller.proc.code[caller.pc]? = some (.step (.call name types args []) yes no))
    (resolved : g.findProc? name = some callee) (ordinary : callee.decl.nativeLeaf.isNone)
    (body : exec g policy fuel caller [] m = .ok (.returned true slots,final)) :
    ∃ ok out k state j, j < fuel ∧
      exec g policy k (frame callee (gatherArgs caller.slots args)) [] m = .ok (.returned ok out,state) ∧
      exec g policy j ⟨caller.proc,if ok then yes else no,restored caller.slots args out⟩ [] state =
        .ok (.returned true slots,final) := by
  let target := frame callee (gatherArgs caller.slots args)
  let continuation := saved caller args yes no
  have opened : advance g policy caller [] m = .ok (.next target [continuation] m) := by
    have found : findProc g name = .ok callee := by simp only [findProc,resolved]
    simp [advance,site,prepare_empty,found,Option.isNone_iff_eq_none.mp ordinary,target,continuation,saved,bind,Except.bind,pure,Except.pure]
  cases fuel with
  | zero => cases body
  | succ fuel =>
    rw [exec,opened] at body
    obtain ⟨ok,out,j,mid,small,called,rest⟩ := under_caller (localStack := []) (continuation := continuation) body
    exact ⟨ok,out,fuel,mid,j,Nat.lt_succ_of_lt small,called,rest⟩

end Vive.Compiler.ValueABI.Results
