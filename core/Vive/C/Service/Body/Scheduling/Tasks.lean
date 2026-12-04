-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Execution

/-!
# Nested scopes in the parsed service body

The frame initializer captures the right operands before pthread creation.
A started child receives these operands from its trampoline. Serial execution
reads the right operands at the call after the left hand side returns. The
shared pair lives in the caller until the two statuses are combined.
-/
namespace Vive.C.Service.Body.Scheduling

open Vive.C.Service.Banks (Pair)
open Vive.C.Service.Banks.Calling (Start)

structure Captured where
  args : List Passing
  banks : Option (List Nat)

def capture (parent : Active) (c : Call) : Option Captured := do
  return ⟨← c.args.mapM (Actual.pass parent),← c.rows.pass parent.frame⟩

inductive Granularity where
  | label
  | effect
  deriving DecidableEq, Repr

structure Scope where
  parent : Thread
  site : Fork
  right : Option Captured
  pair : Pair
  granularity : Granularity

def Scope.parallel (s : Scope) := s.right.isSome

inductive Task where
  | queued
  | active (thread : Thread) (g : Granularity)
  | part (thread : Thread) (block : Block)
  | blocked (thread : Thread) (request : Last) (g : Granularity)
  | done (code : Int) (seen : Local)
  | joined (s : Scope) (left right : Task)
  | exit (code : Int)

abbrev State := Task × World

def Task.stopped : Task → Bool
  | .done .. | .exit .. => true
  | _ => false

def Task.depth : Task → Nat
  | .joined _ l r => max l.depth r.depth + 1
  | _ => 0

def bootAt (g : Granularity) (a : Active) : State := (.active a.toThread g,a.world)

def boot (a : Active) : State := bootAt .label a

inductive Turn where
  | still
  | move (state : State)

def Turn.apply (old : State) : Turn → State
  | .still => old
  | .move next => next

def Turn.place (context : Task → Task) : Turn → Turn
  | .still => .still
  | .move (t,w) => .move (context t,w)

def Scope.pickLeft (s : Scope) (l r : Task) (tick : Nat) : Bool :=
  !l.stopped && (!s.parallel || r.stopped || tick % 2 == 0)

def Scope.resume (s : Scope) (left : Int) (ls : Local) (right : Int) (rs : Local) : Thread :=
  let dst := s.site.next (left != 0) (right != 0)
  let seen := if !s.parallel || s.site.channel then rs else ls
  {s.parent with seen,frame := {s.parent.frame with next := dst}}

def Scope.finish (s : Scope) : Task → Task → Option Task
  | .exit code,_ | _,.exit code => some (.exit code)
  | .done x ls,.done y rs => some (.active (s.resume x ls y rs) s.granularity)
  | _,_ => none

def Task.pending : Task → Bool
  | .queued => true
  | _ => false

end Vive.C.Service.Body.Scheduling
