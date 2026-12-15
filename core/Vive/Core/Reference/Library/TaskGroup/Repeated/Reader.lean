-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Formula.Reader
import Vive.Core.Reference.Library.Adapter.Landing
import Vive.Core.Reference.Library.Adapter.Structure

/-! Check a task over a two-word record that repeats a
    scalar transformation for the second word’s count. The
    reader obtains the recurrence from the actual backedge. -/
namespace Vive.Core.Reference.Library.TaskGroup.Repeated

open Adapter (Formula Number Structured Reader Comparison)

inductive ArgName where | current | count | index | limit deriving DecidableEq
abbrev Expr := Formula ArgName
abbrev Num := Number Expr
abbrev Cells := Structured Expr Empty

def current : Num := .ref (.var .current)
def count : Num := .ref (.var .count)
def previous : Num := .ref (.bin .sub (.var .count) (.lit 1))

def index : Num := .ref (.var .index)
def nextIndex : Num := .ref (.bin .add (.var .index) (.lit 1))
def limit : Num := .ref (.var .limit)

def job (x n : UInt64) := Value.record [.word x,.word n]
def input : Cells := #[.object (.tuple [.word current,.word count]),.vacant,.vacant]
def output (x : Num) : Cells := #[.vacant,.word x,.vacant]
def values (x n i : UInt64) : ArgName → UInt64
  | .current => x
  | .count => n
  | .index => i
  | .limit => i+n

def apply (term : Num) (x n i : UInt64) := (Formula.get term).eval (values x n i)
def visit (term : Num) (x i : UInt64) : Nat → UInt64
  | 0 => x
  | n+1 => visit term (apply term x (n+1).toUInt64 i) (i+1) n

def iterate (term : Num) (x : UInt64) := visit term x 0

inductive Phase where | skip | start | more | finish deriving DecidableEq

private def counter : Phase → Num
  | .start | .skip => count
  | .more | .finish => previous

private def empty (k : Phase) := k == .skip || k == .finish
-- Neither count expression depends on the accumulator.
def allowed (k : Phase) (n : UInt64) := (apply (counter k) 0 n 0 == 0) = empty k

structure Case (phase : Phase) where
  x : UInt64
  n : UInt64
  i : UInt64
  advances : phase = .more ∨ phase = .finish → decide (i+1 < i+n) = !empty phase
  allowed_ : allowed phase n
  policy : RunPolicy
  mem : Memory
  saved : Slots

def source (s : Case phase) : Adapter.Env ArgName Empty :=
  ⟨values s.x s.n s.i,Empty.elim,s.policy,fun _ => s.mem,0,s.saved⟩
def parameters (s : Case phase) := Formula.adapt (source s)
abbrev env (s : Case phase) := (parameters s).structured

def reader (p : Checked) (phase : Phase) : Reader (env (phase := phase)) p where
  compare op a b := match op,a,b with
    | .eq,a,.lit 0 =>
      if h : a = counter phase then
        some ⟨empty phase,fun x => by rw [h]; cases phase <;> exact x.allowed_⟩ else none
    | .lt,a,b =>
      if h : a = nextIndex ∧ b = limit ∧ (phase = .more ∨ phase = .finish) then
        some ⟨!empty phase,fun x => by rw [h.1,h.2.1]; exact x.advances h.2.2⟩ else none
    | _,_,_ => none
  calculate := Formula.calculate source
  primitive := Adapter.structured? parameters

end Vive.Core.Reference.Library.TaskGroup.Repeated
