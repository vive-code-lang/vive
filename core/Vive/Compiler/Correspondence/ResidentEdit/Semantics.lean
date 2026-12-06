-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Worker
import Vive.Compiler.Correspondence.ResidentEdit.Answer
import Vive.Core.Reference.Provider.Execution

/-! Specify one selected wrapper by its invocation. A preflight
    refusal preserves the entire public input. On either ordinary
    handler exit, the wrapper restores the edited resident and state.
    A fault unwinds its saved resources directly. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference
variable {k : Kind} {n : Nat} {w : Worker k n p q} {oracle : Provider.Oracle σ}

theorem Worker.denied (w : Worker k n p q) (u : Given (Absent k n)) :
    Public p q oracle u.x n host answer m final ↔
      answer = .returned false (u.x.args n) ∧ m = u.x.mem ∧ final = host := by
  have effect := w.miss.outputs u
  rw [u.args] at effect
  have unique (result) := w.miss.execution (g:=p) (oracle:=oracle) (host:=host) (result:=result) (final:=m) (k:=final) u
  change ∀ result, Provider.Execution p u.x.policy oracle (Machine.frame q (u.x.args n)) [] u.x.mem host result m final ↔
    result = .returned false (w.miss.slots u) ∧ m = u.x.mem ∧ final = host at unique
  constructor
  · rintro ⟨r,done,rfl⟩
    obtain ⟨rfl,mem,state⟩ := (unique _).mp done
    exact ⟨published effect,mem,state⟩
  · rintro ⟨rfl,mem,state⟩
    exact ⟨_,(unique _).mpr ⟨rfl,mem,state⟩,published effect⟩

def Worker.faultMemory (w : Worker k n p q) (u : Given (Available k n)) (after : Memory) :=
  ParallelReturn.unwind [w.call.saved u] after

def Worker.Live (w : Worker k n p q) (u : Given (Available k n)) (oracle : Provider.Oracle σ) (host : σ) :=
  ∀ ok slots after final, w.call.handlerRun u oracle host (.returned ok slots) after final →
    (∃ v, liveAt slots 0 = .ok v) ∧ n+1 ≤ slots.size

inductive Response (w : Worker k n p q) (u : Given (Available k n)) (oracle : Provider.Oracle σ) (host : σ) :
    Machine.Stop → Memory → σ → Prop where
  | returned (ans : Answer) (handler : w.call.handlerRun u oracle host (.returned ok slots) ans.mem final)
      (args : Library.Prefix (ans.args n) slots) :
      Response w u oracle host (.returned ok (ans.out u.x n)) (ans.final u.x) final
  | fault (handler : w.call.handlerRun u oracle host (.fault why) after final) :
      Response w u oracle host (.fault why) (w.faultMemory u after) final

private theorem Call.ret_mem (call : Call (Available k n) p q) (u : Given (Available k n))
    (run : call.handlerRun u oracle host (.returned ok slots) m final) : .ret ok ∈ call.handler.code := by
  obtain ⟨pc,_,ret⟩ := Provider.Execution.history (supplied := fun _ _ _ _ => True)
    (by unfold Provider.Supplies; intros; trivial) run
  exact Array.mem_of_getElem? ret

private theorem outputs (w : Worker k n p q) (ans : Answer) (u : Given (Available k n))
    (exit_ : .ret ok ∈ w.call.handler.code) :
    publicStop (u.x.args n).size (.returned ok ((w.next ok exit_).slots {u with y:=ans})) = .returned ok (ans.out u.x n) := by
  have prefix_ := (w.next ok exit_).outputs {u with y:=ans}
  rw [Given.result] at prefix_
  rw [←ans.width]
  exact published prefix_

private theorem returns (w : Worker k n p q) (ans : Answer) (u : Given (Available k n))
    (exit_ : .ret ok ∈ w.call.handler.code) (prefix_ : Library.Prefix (ans.args n) slots) :
    Provider.Continues p u.x.policy oracle (w.call.saved u) [] (.returned ok slots) ans.mem h out m final ↔
      out = .returned ok ((w.next ok exit_).slots {u with y:=ans}) ∧ m = ans.final u.x ∧ final = h := by
  rw [Provider.Continues,w.call.receives u ans prefix_]
  have done := (w.next ok exit_).execution (g:=p) (oracle:=oracle) (host:=h) (result:=out) (final:=m) (k:=final) {u with y:=ans}
  rw [Given.mem] at done
  exact done

theorem Response.executed {u : Given (Available k n)} (ans : Response w u oracle host response m final) :
    Public p q oracle u.x n host response m final := by
  cases ans with
  | returned a ran pref =>
    have exit_ := w.call.ret_mem u ran
    exact ⟨_,(w.call.invokes u).mpr ⟨_,_,_,ran,(returns w a u exit_ pref).mpr ⟨rfl,rfl,rfl⟩⟩,outputs w a u exit_⟩
  | fault ran => exact ⟨_,(w.call.invokes u).mpr ⟨_,_,_,ran,⟨rfl,rfl,rfl⟩⟩,rfl⟩

theorem Worker.responds (w : Worker k n p q) (u : Given (Available k n)) (live : w.Live u oracle host) :
    Public p q oracle u.x n host response m final ↔ Response w u oracle host response m final := by
  refine ⟨?_,Response.executed⟩
  rintro ⟨_,full,rfl⟩
  obtain ⟨reply,mid,at_,called,rest⟩ := (w.call.invokes u).mp full
  cases reply with
  | fault why =>
    obtain ⟨rfl,rfl,rfl⟩ := rest
    exact .fault called
  | returned ok slots =>
    obtain ⟨⟨item,found⟩,size⟩ := live _ _ _ _ called
    let y := Answer.accept item slots mid
    have prefix_ : Library.Prefix (y.args n) slots := Answer.prefix_ found size
    have exit_ := w.call.ret_mem u called
    obtain ⟨eq,mem,state⟩ := (returns w y u exit_ prefix_).mp rest
    rw [eq,mem,state,outputs w y u exit_]
    exact .returned y called prefix_

end Vive.Compiler.Correspondence.ResidentEdit
