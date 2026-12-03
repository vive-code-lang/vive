-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Landing
import Vive.Core.Reference.Library.Adapter.Structure

/-! Check a task over a two-word record that repeats a
    scalar transformation for the second word’s count. The
    reader obtains the recurrence from the actual backedge. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Adapter (Formula Number Structured Reader Comparison)

inductive ArgName where | current | count deriving DecidableEq
abbrev Expr := Formula ArgName
abbrev Num := Number Expr
abbrev Cells := Structured Expr Empty

def current : Num := .ref (.var .current)
def count : Num := .ref (.var .count)
def previous : Num := .ref (.bin .sub (.var .count) (.lit 1))

def job (x n : UInt64) := Value.record [.word x,.word n]
def input : Cells := #[.object (.tuple [.word current,.word count]),.vacant,.vacant]
def output (x : Num) : Cells := #[.vacant,.word x,.vacant]
def values (x n : UInt64) : ArgName → UInt64 | .current => x | .count => n
def apply (term : Num) (x n : UInt64) := (Formula.get term).eval (values x n)
def iterate (term : Num) (x : UInt64) : Nat → UInt64
  | 0 => x
  | n+1 => iterate term (apply term x (n+1).toUInt64) n

inductive Phase where | skip | start | more | finish deriving DecidableEq

def allowed : Phase → UInt64 → Prop
  | .skip,n => IR.Cmp.lt.eval 0 n = false
  | .start,n => IR.Cmp.lt.eval 0 n = true
  | .more,n => IR.Cmp.eq.eval (n-1) 0 = false
  | .finish,n => IR.Cmp.eq.eval (n-1) 0 = true

structure Case (phase : Phase) where
  x : UInt64
  n : UInt64
  allowed_ : allowed phase n
  policy : RunPolicy
  mem : Memory
  saved : Slots

def source (s : Case phase) : Adapter.Env ArgName Empty :=
  ⟨values s.x s.n,Empty.elim,s.policy,fun _ => s.mem,0,s.saved⟩
def parameters (s : Case phase) := Formula.adapt (source s)
abbrev env (s : Case phase) := (parameters s).structured

private def compare (phase : Phase) (f : IR.Cmp) (a b : Num) : Option (Comparison (env (phase := phase)) f a b) :=
  match phase with
  | .skip => if h : f = .lt ∧ a = .lit 0 ∧ b = count then
      some ⟨false,fun x => by rw [h.1,h.2.1,h.2.2]; exact x.allowed_⟩ else none
  | .start => if h : f = .lt ∧ a = .lit 0 ∧ b = count then
      some ⟨true,fun x => by rw [h.1,h.2.1,h.2.2]; exact x.allowed_⟩ else none
  | .more => if h : f = .eq ∧ a = previous ∧ b = .lit 0 then
      some ⟨false,fun x => by rw [h.1,h.2.1,h.2.2]; exact x.allowed_⟩ else none
  | .finish => if h : f = .eq ∧ a = previous ∧ b = .lit 0 then
      some ⟨true,fun x => by rw [h.1,h.2.1,h.2.2]; exact x.allowed_⟩ else none

def reader (p : Checked) (phase : Phase) : Reader (env (phase := phase)) p where
  compare := compare phase
  calculate := Formula.calculate source
  primitive := Adapter.structured? parameters

end Vive.Core.Reference.Library.TaskGroup.Repeated
