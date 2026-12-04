-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination.Phase
import Vive.Compiler.Correspondence.Lexical.Owned.Results.Solver

/-!
# Facts about earlier replies in a phase

At a restoration the source can refer to any earlier result
by its public call index. A receipt relates the argument terms
in the preceding tape to the returned slots under the selected
law. Appending replies preserves both the earlier tape and
the value of the earlier reply.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination

open Core Reference Marked Paths
open Vive.Analysis (Infinite)

structure Receipt where
  index : Nat
  target : Target
  bindings : List Binding
  ok : Bool

def before (env : Tape) (index : Nat) : Tape := ⟨env.initial,env.calls.take index⟩

def Receipt.holds (seen : Receipt) (rules : Rules) (env : Tape) :=
  ∃ r, env.calls[seen.index]? = some r ∧ r.ok = seen.ok ∧ rules.reply (before env seen.index) seen.target seen.bindings r

variable {rules : Rules}

theorem Receipt.holds.extend (stored : Receipt.holds c rules env) : Receipt.holds c rules (Exact.received env r) := by
  obtain ⟨x,found,ok,reply⟩ := stored
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp found
  refine ⟨x,by simp only [Exact.received,List.getElem?_append_left bound,found],ok,?_⟩
  simpa [before,Exact.received,List.take_append_of_le_length (Nat.le_of_lt bound)] using reply

structure Knowledge where
  words : Owned.Results.Knowledge
  calls : List Receipt

def empty_ : Knowledge := ⟨.initial [],[]⟩

structure Seen (rules : Rules) (k : Knowledge) (env : Tape) : Prop where
  words : Owned.Results.Evidence k.words (fun _ _ => True) env
  calls : ∀ c ∈ k.calls, c.holds rules env

theorem fresh (args : Slots) : Seen rules empty_ ⟨args,[]⟩ :=
  ⟨Owned.Results.initial (fun _ h => by cases h),by simp [empty_]⟩

def Knowledge.test (k : Knowledge) (t : Test) (b : Bool) := {k with words := k.words.test t b}

theorem Seen.test {t : Test} (h : Seen rules k env) (picked : t.value env = some b) : Seen rules (k.test t b) env :=
  ⟨h.words.test picked,h.calls⟩

def Knowledge.take (k : Knowledge) (t : Target) (xs : List Binding) (bit : Bool) : Knowledge :=
  ⟨k.words.after [],⟨k.words.count,t,xs,bit⟩ :: k.calls⟩

theorem Seen.take {rules : Rules} (h : Seen rules k env) (got : rules.reply env t bs r) :
    Seen rules (k.take t bs r.ok) (Exact.received env r) := by
  refine ⟨h.words.after (fun _ h => by cases h),?_⟩
  simp only [Knowledge.take,List.forall_mem_cons]
  refine ⟨?_,fun _ mem => (h.calls _ mem).extend⟩
  refine ⟨r,by simp [Exact.received,←h.words.1],rfl,?_⟩
  simpa [before,Exact.received,←h.words.1] using got

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Termination
