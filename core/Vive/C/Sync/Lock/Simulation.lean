-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Simulation
import Vive.C.Sync.Lock.Run
import Vive.C.Sync.Lock.Bindings

/-! A successful symbolic path through the issued C unit expands into the same execution for each assignment satisfying the branch predicate. The trace of physical effects comes from the actual parsed provider and header. Larger interaction budgets retain the same returned observation. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program Env Term Valid Test Slots Return symbolic concrete)
open Native (TestHead Descriptor cost)
open Native.Bind (head)

open Callback.Workers (Map Preserves)
variable {W V X Y N α β : Type} {p : Program} {a : Engine W V N α} {b : Engine X Y UInt64 β}

structure Refines (f : Map W V X Y) (num : N → UInt64) (obj : α → β) (a : Engine W V N α) (b : Engine X Y UInt64 β) : Prop where
  preserves : Preserves f a.algebra b.algebra
  mapped : ∀ (q : Native.Question W V) {r}, a.decode q = some r → b.decode (Native.Bind.question f q) = some (r.rename num obj)
  answered : ∀ slots r reply, b.answer (f.slots slots) (r.rename num obj) (reply.rename num obj) = (a.answer slots r reply).map f.result

namespace Refines
variable {f : Map W V X Y} {num : N → UInt64} {obj : α → β} {s : Native.Head W V} {bytes : UInt64}

theorem began (valid : Refines f num obj a b) (entry : start p (cost p) sym a.algebra modes args = some s) :
    start p (cost p) sym b.algebra modes (f.slots args) = some (head f s) := by
  obtain ⟨state,go,finish_⟩ := Option.bind_eq_some.mp entry
  unfold start
  rw [Native.Bind.boot,go]
  exact Native.Bind.seek valid.preserves finish_ (Nat.le_refl _)

variable [DecidableEq N] [DecidableEq α]

private theorem send (valid : Refines f num obj a b) {op : Event N α} (given : a.post p s op = some v)
    (call : run header text h (service i (op.request.rename num obj)) (op.request.rename num obj) bytes =
      some ⟨op.reply.rename num obj,k,es⟩) :
    b.step bytes p (cost p) header text service i (head f s) h = some ⟨head f v,op.rename num obj,k,es⟩ := by
  cases s <;> try contradiction
  rename_i q
  have asked : a.decode q = some op.request := by
    by_cases yes : a.decode q = some op.request
    · exact yes
    · simp [Engine.post,guard,yes] at given
      cases given
  simp only [Engine.post,asked,beq_self_eq_true,guard,↓reduceIte] at given
  change (a.answer q.args op.request op.reply).bind _ = some v at given
  obtain ⟨ans,put,more⟩ := Option.bind_eq_some.mp given
  obtain ⟨next_,chosen,ok⟩ := Option.bind_eq_some.mp more
  have done_ := Native.Bind.seek valid.preserves ok (Nat.le_refl _)
  have operands_ := valid.mapped q asked
  have writes := valid.answered q.args op.request op.reply
  change b.answer (Native.Bind.question f q).args (op.request.rename num obj) (op.reply.rename num obj) = _ at writes
  rw [put] at writes
  simp [Engine.step,head,operands_,call,writes,Native.next,Native.Bind.answer,chosen,done_,Event.rename]

theorem consumed (valid : Refines f num obj a b) (script : a.posts p s xs = some (.ret val))
    (given : IssuedAt bytes header text service i h (xs.map (Event.rename num obj)) k es) (fuel : xs.length ≤ n) :
    b.consume bytes p (cost p) header text service i (head f s) h n =
      some ⟨f.result val,xs.map (Event.rename num obj),k,es⟩ := by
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
      have finish_ : finish h (head f s) = none := by cases s <;> first | rfl | contradiction
      have more := ih rest tail (Nat.le_of_succ_le_succ fuel)
      simp only [Engine.consume,finish_,got,more,bind,Option.bind]
      rfl

theorem executes (valid : Refines f num obj a b)
    (path : (start p (cost p) sym a.algebra modes args).bind (a.posts p · xs) = some (.ret val))
    (calls : IssuedAt bytes header text service 0 h (xs.map (Event.rename num obj)) k es) (fuel : xs.length ≤ n) :
    b.execute bytes p sym header text modes (f.slots args) service h n =
      some ⟨f.result val,xs.map (Event.rename num obj),k,es⟩ := by
  obtain ⟨_,first,posted⟩ := Option.bind_eq_some.mp path
  simp only [Engine.execute,valid.began first]
  exact valid.consumed posted calls fuel
end Refines

variable {p : Program} {s : TestHead} {e : Env} {test : Option Test}

def log (e : Env) (rs : List (Event Term)) := rs.map (Event.map e.eval)

theorem wordRefines (valid : Valid e test) : Refines e.map e.eval e.eval (words (symbolic test)) (words concrete) :=
  ⟨valid.preserves,fun q _ found => mapped e.map q found,answered e.map⟩

theorem begun (valid : Valid e test) (entry : start p (cost p) sym (symbolic test) modes args = some s) :
    start p (cost p) sym concrete modes (e.map.slots args) = some (head e.map s) := (wordRefines valid).began entry

theorem consumed (valid : Valid e test) (script : posts p test s xs = some (.ret val))
    (given : Issued header text service i h (log e xs) k es) (fuel : xs.length ≤ n) :
    consume p (cost p) header text service i (head e.map s) h n =
      some ⟨e.map.result val,log e xs,k,es⟩ := (wordRefines valid).consumed script given fuel

def Path (p : Program) (sym : String) (test : Option Test) (modes : List Callback.Workers.Mode)
    (args : Slots Term Nat) (ops : List (Event Term)) (value : Return Term Nat) :=
  (start p (cost p) sym (symbolic test) modes args).bind (posts p test · ops) = some (.ret value)
instance : Decidable (Path p sym test modes args ops value) := by unfold Path; infer_instance

theorem Path.executes (path : Path p sym test modes args xs val) (valid : Valid e test)
    (calls : Issued header text service 0 h (log e xs) k es) (fuel : xs.length ≤ n) :
    execute p sym header text modes (e.map.slots args) service h n =
      some ⟨e.map.result val,log e xs,k,es⟩ := (wordRefines valid).executes path calls fuel

end Vive.C.Sync.Lock
