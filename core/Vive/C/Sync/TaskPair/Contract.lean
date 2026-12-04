-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Sequence

/-! The first job returns its input in the appropriate tagged arm. The second returns a configured success value when its input is nonzero. With zero input it polls for cancellation and returns its configured error. The caller adds a failure bias to the first job and sums both results using wrapping word addition. -/
namespace Vive.C.Sync.TaskPair

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)

structure Config where
  bias : UInt64
  error : UInt64
  success : UInt64
  deriving DecidableEq, Repr

def request : Config := ⟨2,41,19⟩

def Config.result (c : Config) (n : UInt64) := if n = 0 then n + c.bias + c.error else n + c.success

def Config.answer (c : Config) (n : UInt64) (key : Option UInt64) (started : Bool) :=
  if key.isNone then none else if started then some (c.result n) else some n

def param (zero : Bool) := if zero then Term.word 0 else Native.second

def Config.expression (c : Config) (zero : Bool) :=
  if zero then Term.plus (.plus (param zero) (.word c.bias)) (.word c.error) else .plus (param zero) (.word c.success)

def tag (zero : Bool) := Term.word (if zero then 1 else 0)
def Config.sibling (c : Config) (zero : Bool) := Term.word (if zero then c.error else c.success)

def keys (n : UInt64) (key : Option UInt64) := Keys.mk (key.getD 0) n
def zero (n : UInt64) := decide (n = 0)

theorem param_eq (x : Keys) : x.env.eval (param (zero x.count)) = x.count := by
  by_cases hn : x.count = 0
  · simp [param,zero,hn,Callback.Workers.Env.eval]
  · simp only [param,zero,hn,decide_false,Bool.false_eq_true,↓reduceIte]; rfl

theorem expression_eq (c : Config) (x : Keys) : x.env.eval (c.expression (zero x.count)) = c.result x.count := by
  unfold Config.expression Config.result
  by_cases hn : x.count = 0
  · have eq : zero x.count := decide_eq_true hn
    simp [eq,hn,zero,param,Callback.Workers.Env.eval]
  · have eq : zero x.count = false := decide_eq_false hn
    simp only [eq,hn,Bool.false_eq_true,↓reduceIte]; rfl

def opening := [Recipe.created .newToken (some Native.first), Recipe.ack .cloneToken]
def retiring := [Recipe.ack .releaseToken, Recipe.ack .releaseToken]
def cancel := Recipe.ack .signal
def poll (n : UInt64) := Recipe.value .check n
def reactions (z : Bool) (tries : Nat) := if z then List.replicate tries (poll 0) ++ [cancel,poll 1,cancel] else []

def script (z allocated started : Bool) (tries : Nat) :=
  if allocated then opening ++ (if started then reactions z tries else []) ++ retiring else Recipe.denial

def history (n : UInt64) (key : Option UInt64) (started : Bool) (tries : Nat) :=
  notes (keys n key) (script (zero n) key.isSome started tries)

def Result (c : Config) (arg : UInt64) (key : Option UInt64) (started : Bool) (v : Option UInt64) (log : List Scheduled.Note) :=
  v = c.answer arg key started ∧ ∃ tries, log = history arg key started tries

end Vive.C.Sync.TaskPair
