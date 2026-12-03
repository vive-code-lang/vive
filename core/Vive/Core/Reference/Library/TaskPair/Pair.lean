-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Respond
import Vive.Core.Reference.Library.TaskGroup.Workers.Slots

/-! Identify the two task attempts selected by the launch
    gate. The parent's two exit paths each release one
    token and restore the corresponding public slots. -/
namespace Vive.Core.Reference.Library.TaskPair

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark observe quiet Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}

open Dialogue.Scheduled (Writes)
open Vive.Memory (Interleave)

def input (id_ : UInt64) (left right : Value) : Slots := #[packed id_,some left,some right,none,none]
def output (id_ : UInt64) (left right : Value) : Slots := #[packed id_,none,none,some left,some right]

def inputs (n : Nat) : Cells := #[itemAt n 0,itemAt n 1,itemAt n 2,.vacant,.vacant]
def child (i : Nat) : Cells := #[itemAt 1 i,itemAt 1 0,.vacant]
def posts : Cells := #[itemAt 2 1,.vacant,.vacant,itemAt 2 2,itemAt 1 2]
def layout_ : Writes := .bind #[.vacant,.value,.value]

structure Bindings where
  share : Target
  retire : Target
  left : Target
  right : Target

def retire (b : Bindings) (yes : Bool) : Route :=
  let arg := if yes then itemAt 0 1 else itemAt 1 0
  let done_ := Route.done yes (if yes then posts else inputs 2)
  .call b.retire #[arg] TaskGroup.Workers.release done_ done_

def launch (b : Bindings) : Route :=
  .dispatch b.left b.right (child 1) (child 2) (retire b true) (retire b false) layout_ layout_

def pair (b : Bindings) : Route := .call b.share #[itemAt 0 0,.vacant] TaskGroup.Workers.retain (launch b) (launch b)

def ports (b : Bindings) : Dialogue.Ports := fun name =>
  if name = b.share then some TaskGroup.Workers.retain else if name = b.retire then some TaskGroup.Workers.release else none

structure Child (p : Checked) (name : Target) extends Method p name where
  plain : proc.decl.nativeLeaf = none
  run_ : Attempt p proc

def child? (p : Checked) (name : Target) : Option (Child p name) := do
  let method ← Dialogue.method? p name
  if h : method.proc.decl.nativeLeaf.isNone then return ⟨method,by simpa using h,←attempt? p method.proc⟩
  none

structure Pair (p : Checked) (q : CheckedProc) where
  b : Bindings
  share : Atomic p b.share .clone
  cloned : Selection p share.name
  release : Atomic p b.retire .release
  retired : Selection p release.name
  left : Child p b.left
  right : Child p b.right
  plan : Summary observe p q (inputs 0) return_
  same : plan.route = pair b

def pair? (p : Checked) (q : CheckedProc) : Option (Pair p q) := do
  let names := Dialogue.callees p q
  let (_,share) ← names.find? (·.1 == "cancel_clone")
  let (_,retire) ← names.find? (·.1 == "cancel_release")
  let pc ← (Parallel.gates q).head?
  let gate ← (Parallel.site q pc).toOption
  let b := Bindings.mk share retire (.procedure gate.left.name) (.procedure gate.right.name)
  let clone ← atomic? p b.share .clone
  let release ← atomic? p b.retire .release
  let plan ← Dialogue.Scheduled.summarize? quiet (ports b) p q (inputs 0) (fun next pc s =>
    Dialogue.Scheduled.terminal pc s <|> Dialogue.Scheduled.dispatchWith (fun _ _ _ => rfl) next layout_ layout_ pc s)
  if eq : plan.route = pair b then
    return ⟨b,clone,←select? p clone.name,release,←select? p release.name,←child? p b.left,←child? p b.right,plan,eq⟩
  none

def scope (a : UInt64) (xs : List Mark) (b : UInt64) := [Mark.atomic (.cloned a)] ++ xs ++ [Mark.atomic (.released b)]

inductive Journal (s : Pair p proc) (driver : Driver σ) (policy : RunPolicy) (key : UInt64) (a b : Value) :
    List Mark → Bool → Slots → Prop where
  | refused : Journal s driver policy key a b (scope key [] key) false (input key a b)
  | both (l : Received s.left.run_ driver policy a key xs left i v)
      (r : Received s.right.run_ driver policy b key ys right j w) (order : Interleave xs ys log) :
    Journal s driver policy key a b (scope key log j) true (output i (outcome left v) (outcome right w))

end Vive.Core.Reference.Library.TaskPair
