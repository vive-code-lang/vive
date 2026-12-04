-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Context
import Vive.C.Objects.Managed.Symbolic.Comparisons
import Vive.C.Objects.Managed.Symbolic.Scopes
import Vive.C.Service.Body.Objects.Run

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

/-- Additional abstract actions handle unmaterialized parameter words.
    All operations on fully represented data use the typed C evaluator. -/
def symbolic (k : Nat) (f : Frame) (w : World) : Storage.Action → Option (Option String × World)
  | .assign dst src => do return (none, ← copy f w dst src)
  | .branch expr target => do
    let b ← test k f w expr
    return (if b then some target else none,w)
  | _ => none

private theorem added (band : Above k e) (op : Storage.Action) :
    Through (last e) (symbolic k f w op) ((op.run (context allow f)).runOne (fill e w)) := by
  intro v hit
  cases op with
  | assign dst src =>
    obtain ⟨out,go,ok⟩ := Option.bind_eq_some.mp hit
    cases ok
    exact copied go
  | branch test_ target =>
    obtain ⟨b,go,ok⟩ := Option.bind_eq_some.mp hit
    cases ok
    exact Storage.Observations.branch (condition band go) (boolTruth b)
  | _ => cases hit

def perform (k : Nat) (allow : Bool) (f : Frame) (w : World) (op : Storage.Action) :=
  (op.run (localContext allow f)).runOne w <|> symbolic k f w op

theorem perform_to (band : Above k e) (op : Storage.Action) :
    Through (last e) (perform k allow f w op) ((op.run (context allow f)).runOne (fill e w)) := by
  unfold perform
  cases plain : (op.run (localContext allow f)).runOne w with
  | none => exact added band op
  | some v =>
    rw [instruction f op plain]
    exact Through.returns rfl

def sequence (k : Nat) (allow : Bool) (f : Frame) (stop : Storage.Destination) (w : World) :
    List Storage.Action → Option (Storage.Destination × World)
  | [] => some (stop,w)
  | x::rest => do
    let (label,w) ← perform k allow f w x
    if let some y := label then return (.label y,w)
    sequence k allow f stop w rest

theorem sequence_to (band : Above k e) (xs : List Storage.Action) :
    Through (last e) (sequence k allow f stop w xs) (Storage.steps (context allow f) stop (fill e w) xs) := by
  induction xs generalizing w with
  | nil => apply Through.returns; rfl
  | cons x xs ih =>
    apply Through.bind (perform_to band x)
    rintro ⟨opt,w⟩
    cases opt
    · exact ih
    · apply Through.returns; rfl

def execute (k : Nat) (a : Active) (b : Storage.Block) (allow : Bool) : Option Status := do
  let (next,w) ← sequence k allow a.frame b.next a.world b.actions
  match next with
  | .label target => return a.jump w target
  | .result n => return ret {a with world:=w} n

theorem execute_to (band : Above k e) (code : Storage.Block) :
    Through (status e) (execute k a code allow) (Objects.execute (active e a) code allow) := by
  apply Through.bind (sequence_to band code.actions)
  rintro ⟨dest,w⟩
  cases dest with
  | label target => apply Through.returns; rfl
  | result n =>
    apply Through.returns
    exact ret_same (a:={a with world:=w})

end Vive.C.Objects.Managed.Symbolic
