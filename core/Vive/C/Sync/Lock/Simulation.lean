-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Run
import Vive.C.Sync.Lock.Bindings

/-! A successful symbolic path through the issued C unit expands into the same execution for each assignment satisfying the branch predicate. The trace of physical effects comes from the actual parsed provider and header. Larger interaction budgets retain the same returned observation. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program Env Term Valid Test Slots Return symbolic concrete)
open Native (TestHead Descriptor cost)
open Native.Bind (head)
variable {p : Program} {s : TestHead} {e : Env} {test : Option Test}

def log (e : Env) (rs : List (Event Term)) := rs.map (Event.map e.eval)

theorem begun (valid : Valid e test) (entry : start p (cost p) sym (symbolic test) modes args = some s) :
    start p (cost p) sym concrete modes (e.map.slots args) = some (head e.map s) := by
  obtain ⟨state,go,finish_⟩ := Option.bind_eq_some.mp entry
  unfold start
  rw [Native.Bind.boot,go]
  exact Native.Bind.seek valid.preserves finish_ (Nat.le_refl _)

private theorem send (valid : Valid e test) {op : Event Term} (given : post p test s op = some v)
    (call : run header text h (service i (op.request.map e.eval)) (op.request.map e.eval) =
      some ⟨op.reply.map e.eval,k,es⟩) :
    step p (cost p) header text service i (head e.map s) h = some ⟨head e.map v,op.map e.eval,k,es⟩ := by
  cases s <;> try contradiction
  rename_i q
  have asked : decode q = some op.request := by
    by_cases yes : decode q = some op.request
    · exact yes
    · simp [post,guard,yes] at given
      cases given
  simp only [post,asked,beq_self_eq_true,guard,↓reduceIte] at given
  change (answer q.args op.request op.reply).bind _ = some v at given
  obtain ⟨ans,put,more⟩ := Option.bind_eq_some.mp given
  obtain ⟨next_,chosen,ok⟩ := Option.bind_eq_some.mp more
  have done_ := Native.Bind.seek valid.preserves ok (Nat.le_refl _)
  have operands_ := mapped e.map q asked
  have writes := answered e.map q.args op.request op.reply
  change answer (Native.Bind.question e.map q).args (op.request.map e.eval) (op.reply.map e.eval) = _ at writes
  rw [put] at writes
  change decode _ = some (op.request.map e.eval) at operands_
  simp [step,head,operands_,call,writes,Native.next,Native.Bind.answer,chosen,done_,Event.map]

theorem consumed (valid : Valid e test) (script : posts p test s xs = some (.ret val))
    (given : Issued header text service i h (log e xs) k es) (fuel : xs.length ≤ n) :
    consume p (cost p) header text service i (head e.map s) h n =
      some ⟨e.map.result val,log e xs,k,es⟩ := by
  induction xs generalizing s i h es n with
  | nil =>
    cases script
    cases given
    cases n <;> rfl
  | cons r rs ih =>
    cases n
    · cases fuel
    obtain ⟨t,one,rest⟩ := Option.bind_eq_some.mp script
    cases given with
    | more ran tail =>
      have got := send valid one ran
      have finish_ : finish h (head e.map s) = none := by cases s <;> first | rfl | contradiction
      have more := ih rest tail (Nat.le_of_succ_le_succ fuel)
      simp only [consume,finish_,got,more,bind,Option.bind]
      rfl

def Path (p : Program) (sym : String) (test : Option Test) (modes : List Callback.Workers.Mode)
    (args : Slots Term Nat) (ops : List (Event Term)) (value : Return Term Nat) :=
  (start p (cost p) sym (symbolic test) modes args).bind (posts p test · ops) = some (.ret value)
instance : Decidable (Path p sym test modes args ops value) := by unfold Path; infer_instance

theorem Path.executes (path : Path p sym test modes args xs val) (valid : Valid e test)
    (calls : Issued header text service 0 h (log e xs) k es) (fuel : xs.length ≤ n) :
    execute p sym header text modes (e.map.slots args) service h n =
      some ⟨e.map.result val,log e xs,k,es⟩ := by
  obtain ⟨_,first,posted⟩ := Option.bind_eq_some.mp path
  simp only [execute,begun valid first]
  exact consumed valid posted calls fuel

end Vive.C.Sync.Lock
