-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Atomic
import Vive.Core.Reference.Library.Dialogue.Scheduled.Dispatch

/-! A cooperative task returns either its value or its error
    along with the token provided by its callback. On the
    error exit the task requests cancellation on that token. -/
namespace Vive.Core.Reference.Library.TaskPair

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark observe quiet Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)

abbrev visit (d : Driver σ) := TaskGroup.Scheduled.run d

def attempt (job : Value) (id_ : UInt64) : Slots := #[some job,packed id_,none]
def args (job : Value) (id_ : UInt64) : Slots := #[some job,packed id_,none,none]
def reply (id_ : UInt64) (ok : Bool) (v : Value) : Slots :=
  if ok then #[none,packed id_,some v,none] else #[none,packed id_,none,some v]
def result (id_ : UInt64) (ok : Bool) (v : Value) : Slots := #[none,packed id_,some (outcome ok v)]
def request (id_ : UInt64) (ok : Bool) : List Mark := if ok then [] else [.atomic (.set id_)]

def Accepts (f : Method p dst) (d : Driver σ) (policy : RunPolicy) (job : Value) (id_ : UInt64) :=
  ∀ xs tag out, visit d p policy f.proc (args job id_) xs tag out → ∃ key_ v, Prefix (reply key_ tag v) out

def Callback (f : Method p dst) (d : Driver σ) (policy : RunPolicy) (job : Value) (id_ : UInt64)
    (xs : List Mark) (tag : Bool) (key_ : UInt64) (v : Value) :=
  ∃ out, visit d p policy f.proc (args job id_) xs tag out ∧ Prefix (reply key_ tag v) out

def taskInputs : Cells := #[itemAt 0 0,itemAt 0 1,.vacant]
def work : Replies := ⟨#[.vacant,.value,.value,.vacant],#[.vacant,.value,.vacant,.value]⟩
def code (n : Nat) (ok : Bool) : Cell :=
  .object (.tuple [.word (.lit (if ok then 0 else 1)),.atom (n,if ok then 2 else 3)])
def finish (n : Nat) (ok : Bool) : Script := .done true #[.vacant,itemAt n 1,code n ok]

def body (callback cancel : Target) : Script :=
  let no := Script.call cancel #[itemAt 0 1] TaskGroup.Lane.check (finish 1 false) (finish 1 false)
  .call callback #[itemAt 0 0,itemAt 0 1,.vacant,.vacant] work (finish 0 true) no

structure Attempt (p : Checked) (q : CheckedProc) where
  callback : Target
  method : Method p callback
  ordinary : method.proc.decl.nativeLeaf = none
  cancel : Target
  issue : Atomic p cancel .request
  issued : Selection p issue.name
  plan : Summary observe p q taskInputs return_
  same : plan.route = .of (body callback cancel)

def attempt? (p : Checked) (q : CheckedProc) : Option (Attempt p q) := do
  let names := Dialogue.callees p q
  let (_,callback) ← names.find? (·.1 != "cancel_request")
  let (_,cancel) ← names.find? (·.1 == "cancel_request")
  let method ← Dialogue.method? p callback
  let issue ← atomic? p cancel .request
  let script := body callback cancel
  let plan ← Dialogue.Scheduled.summarize? quiet script.ports p q taskInputs (fun _ => Dialogue.Scheduled.terminal)
  if valid : method.proc.decl.nativeLeaf.isNone ∧ plan.route = .of script then
    return ⟨callback,method,by simpa using valid.1,cancel,issue,←select? p issue.name,plan,valid.2⟩
  none

end Vive.Core.Reference.Library.TaskPair
