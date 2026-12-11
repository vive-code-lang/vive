-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution
import Vive.Core.Reference.Library.WordDeque.Acquire.Reader
import Vive.Core.Reference.Library.Call

/-! Recover the role produced inside the scoped match. The caller’s
    actual first call acquires the exact iterator, and the remaining
    instructions observe it without returning it beyond its lifetime. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Acquire
open Adapter

open Machine
def pc : Operation → Nat | .iter => 0 | .range => 4
def locals : Operation → Nat | .iter => 7 | .range => 11
def roleSlot : Operation → Nat | .iter => 3 | .range => 7
def params : Operation → List Nat | .iter => [0,3] | .range => [0,5,6,7]
def yes (q : Operation) := pc q+1

private def code (q : Operation) (name : String) (refusal : Nat) : List Instr :=
  (match q with
    | .iter => []
    | .range => [.step (.set 14 (.reg 1)) 1 1,.step (.set 15 (.reg 2)) 2 2,
                 .step (.set 5 (.reg 1)) 3 3,.step (.set 6 (.reg 2)) 4 4]) ++
    [.step (.call name [] (params q) []) (yes q) refusal]

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  target : Library.Worker p (Provider p q)
  selected : target.proc.decl.sourceName = "deque_" ++ q.name
  vacant : VacantLocals proc (locals q)
  refusal : Nat
  leading : proc.code.toList.take (pc q+1) = code q target.name refusal
  observer : Observer p q proc

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) :
    Option (Certificate p proc q) := do
  let some (.step _ _ refusal) := proc.code[pc q]? | none
  let t ← Library.Worker.find? p proc (pc q) (provider? p · q)
  if h : t.proc.decl.sourceName = "deque_" ++ q.name ∧ VacantLocals proc (locals q) ∧
      proc.code.toList.take (pc q+1) = code q t.name refusal then
    return ⟨t,h.1,h.2.1,refusal,h.2.2,← observer? p proc q⟩
  none

private theorem site (c : Certificate p proc q) (i : Nat) (h : i < pc q+1) :
    proc.code[i]? = (code q c.target.name c.refusal)[i]? := by
  simpa [List.getElem?_take,h] using congrArg (fun xs => xs[i]?) c.leading

private def copies (r : Request) (a b c d : Option Value) : Slots :=
  #[some r.deq.view,word r.a,word r.b,none,none,c,d,none,none,none,none,none,none,none,a,b]
private def before (q : Operation) (r : Request) :=
  match q with
  | .iter => #[some r.deq.view,none,none,none,none,none,none,none,none,none]
  | .range => copies r (word r.a) (word r.b) (word r.a) (word r.b)

private theorem setup (c : Certificate p proc q) (r : Request) :
    exec p r.policy (fuel+pc q) (frame proc (r.args true q.arity)) [] r.mem =
      run p r.policy proc r.mem fuel (pc q) (before q r) := by
  rw [frame,entry_vacant_locals c.vacant]
  cases q
  · rfl
  · let a := word r.a
    let b := word r.b
    have s : runOp r.policy (copies r none none none none) r.mem (.set 14 (.reg 1)) =
        .ok ⟨true,copies r a none none none,r.mem⟩ := rfl
    have t : runOp r.policy (copies r a none none none) r.mem (.set 15 (.reg 2)) =
        .ok ⟨true,copies r a b none none,r.mem⟩ := rfl
    have u : runOp r.policy (copies r a b none none) r.mem (.set 5 (.reg 1)) =
        .ok ⟨true,copies r a b a none,r.mem⟩ := rfl
    have v : runOp r.policy (copies r a b a none) r.mem (.set 6 (.reg 2)) =
        .ok ⟨true,copies r a b a b,r.mem⟩ := rfl
    exact (step (site c 0 (by decide)) s).trans ((step (site c 1 (by decide)) t).trans
      ((step (site c 2 (by decide)) u).trans (step (site c 3 (by decide)) v)))

private theorem called (c : Certificate p proc q) :
    proc.code[pc q]? = some (.step (.call c.target.name [] (params q) []) (yes q) c.refusal) := by
  rw [site c (pc q) (by omega)]
  cases q <;> rfl

def resumed (q : Operation) (proc : CheckedProc) (refusal : Nat) (r : Request) : Machine.Frame :=
  let slots := restoreArgs (moveArgs (before q r) (params q)) (params q) (q.out r)
  ⟨proc,if (q.role r).isSome then yes q else refusal,slots⟩

theorem carries (q : Operation) (proc : CheckedProc) (refusal : Nat) (r : Request) :
    (resumed q proc refusal r).slots[roleSlot q]? = some (q.result r) ∧
    (resumed q proc refusal r).slots[0]? = some (some r.deq.view) := by
  cases q <;> simp [resumed,roleSlot,restoreArgs,moveArgs,before,params,Operation.out,Operation.params,
    copies,Array.set!_eq_setIfInBounds]

def Certificate.enterCost (c : Certificate p proc q) := c.target.cert.worker.cost.fixed+1+pc q

theorem Certificate.entered (c : Certificate p proc q) (r : Request) :
    ∃ unused < c.enterCost, ∀ extra,
      exec p r.policy (c.enterCost+extra) (frame proc (r.args true q.arity)) [] r.mem =
        exec p r.policy (unused+extra) (resumed q proc c.refusal r) [] r.mem := by
  have worker : Returns p r.policy c.target.cert.worker.cost.fixed (frame c.target.proc (q.args r)) r.mem
      (q.role r).isSome (q.out r) r.mem := c.target.cert.worker.executes r
  obtain ⟨full,done,pref⟩ := worker
  have passed : prepareCall (before q r) (params q) [] = .ok (some (q.args r,[])) := by cases q <;> rfl
  let caller : Machine.Frame := ⟨proc,pc q,before q r⟩
  obtain ⟨unused,lt,run⟩ := ParallelReturn.prepared_call_exec caller (called c) passed
    c.target.found c.target.ordinary done []
  refine ⟨unused,by unfold enterCost; omega,fun extra => ?_⟩
  have rw_ := run extra
  have bound : (params q).length ≤ (q.out r).size := by cases q <;> exact Nat.le_refl _
  change _ = exec p _ _ ⟨proc,_,restoreArgs (moveArgs (before q r) (params q)) (params q) full⟩ [] r.mem at rw_
  rw [pref.restore bound] at rw_
  rw [enterCost,Nat.add_right_comm,setup c r]
  exact rw_

end Acquire

end Vive.Core.Reference.Library.WordDeque
