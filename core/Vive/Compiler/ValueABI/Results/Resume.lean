-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Actuals
import Vive.Compiler.ValueABI.Results.Join
import Vive.Core.Reference.Provider.Caller

/-!
# Resuming a value caller

On success the caller recovers all the callee's return words. Give
them fresh symbolic identities and retain their joint predicate. This
keeps tags, active domains and padding correlated across later copies.
-/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine SlotTransfer
variable {entry : Plan} {s : Bindings entry} {args : List Nat}

private def reserve (s : Bindings entry) : List Nat → Bindings entry
  | [] => s
  | i::xs => reserve (s.fresh i) xs

private theorem reserved (h : Covers s slots) (values : Filled slots xs) : Covers (reserve s xs) slots := by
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
  (subst (product b.homes args) n (schema.output.plan 0)).map b.require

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

private def saved (caller : Frame) (args : List Nat) (yes no : Nat) : Continuation :=
  ⟨{caller with slots := moveArgs caller.slots args},args,[],yes,no⟩

/-- Split the actual successful machine execution into the invocation
and the resumed caller. Refusing callees can also reach a caller's
success; they resume at its failure successor. -/
theorem split_call (site : caller.proc.code[caller.pc]? = some (.step (.call name types args []) yes no))
    (resolved : g.findProc? name = some callee) (ordinary : callee.decl.nativeLeaf.isNone)
    (body : exec g policy fuel caller [] m = .ok (.returned true slots,final)) :
    ∃ ok out k state j,
      exec g policy k (frame callee (actuals caller.slots args)) [] m = .ok (.returned ok out,state) ∧
      exec g policy j ⟨caller.proc,if ok then yes else no,restored caller.slots args out⟩ [] state =
        .ok (.returned true slots,final) := by
  let target := frame callee (actuals caller.slots args)
  let continuation := saved caller args yes no
  have opened : advance g policy caller [] m = .ok (.next target [continuation] m) := by
    have found : findProc g name = .ok callee := by simp only [findProc,resolved]
    simp [advance,site,prepare,found,Option.isNone_iff_eq_none.mp ordinary,target,continuation,saved,bind,Except.bind,pure,Except.pure]
  have history := Provider.Execution.of_exec (oracle := Provider.closed) (host := ()) body
  have pending := (Provider.Execution.after opened).mp history
  obtain ⟨result,mid,_,worker,then_⟩ := (Provider.Execution.under_iff (stack := []) (saved := continuation) (tail := [])).mp pending
  cases result with
  | fault _ => cases then_.1
  | returned ok out =>
    obtain ⟨_,k,run⟩ := worker.closed
    obtain ⟨_,j,rest⟩ := (show Provider.Execution .. from then_).closed
    exact ⟨ok,out,k,mid,j,run,rest⟩

end Vive.Compiler.ValueABI.Results
