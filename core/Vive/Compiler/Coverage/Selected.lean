-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Compiler.Optimization.Selected

/-! Identify the two engines behind an optimizer comparison and each
capability gate. The corresponding source-link claims are reported
by the lexical and package readers. -/
namespace Vive.Compiler.Coverage
open Core ProofReport
open JsonOutput (Value encode)
open Optimization.Selected (Method gate)

private def engine (p : Checked) := if Optimization.Banks.scheduled p then "scheduler" else "serial"

private def describe : Method → String
  | .serial => "serial"
  | .clock => "scheduler clock"
  | .banks => "bank transfer"
  | .projected => "scheduled projection"

private def denials (report : Value) (key : String) (r : Core.Result Unit) : Value :=
  match r with
  | .ok () => report
  | .error reason => withField report key (encode reason)

private def status (links : List (String × Value)) (key : String) :=
  match links.lookup key with
  | some (.object fields) => (fields.lookup "status").getD Value.null
  | _ => Value.null

def selectedExecution (p q : Checked) (name : String) (old : Optimization.Selected.Ordinary p q name)
    (links : List (String × Value) := []) (choices : List Optimization.Worker := []) : Value :=
  let left := gate p
  let right := gate q
  let pair := Optimization.Selected.compare p q name old choices
  let call := pair.isOk && left.isOk && right.isOk
  let earlier := if Optimization.Banks.scheduled p then "sourceSchedule" else "sourceProgram"
  let body := match pair with
    | .error why => unsupported p name none why
    | .ok c =>
      let options := if c.arbitrary then "arbitrary" else "default"
      let cfg := if c.arbitrary then "any common scheduler options" else "the default scheduler options"
      let method := match c with
        | .direct d => describe d.method
        | .switched _ => "serial replay"
        | .replayed _ => "schedule replay"
      let cert := proved
        ["Vive.Compiler.Optimization.Selected.Comparison.runWith","Vive.Compiler.Optimization.Selected.Comparison.callable",
         "Vive.Compiler.Optimization.Selected.invoke","Vive.Compiler.Optimization.Selected.reject"]
        ["The engines selected by Scheduler.callable for the linked and prepared graphs have the same completed observations",
         "A completed observation includes the return or refusal and all public argument slots, or a fault, with final memory",
         "The callable comparison applies when both dispatch capability checks succeed. A failed check returns its diagnostic before execution"]
        ["Typed arguments of the selected Core entry, a common policy and initial memory. The serial engine is Machine.exec with a closed provider",
         s!"Each scheduled execution uses its declared entry grants and {cfg}. Scheduler.callable uses the default options",
         "Instruction counts and fault location text are abstracted"]
      withField (withField cert "comparison" (encode method)) "scheduleOptions" (encode options)
  let body := withField body "inputClaims" (JsonOutput.object [("selectedLink",status links "selectedLink"),(earlier,status links earlier)])
  let body := withField (withField body "sourceEngine" (encode (engine p))) "targetEngine" (encode (engine q))
  let body := withField (withField body "sourceCallable" (encode left.isOk)) "targetCallable" (encode right.isOk)
  let body := denials (denials body "sourceDenial" left) "targetDenial" right
  withField body "callableComparison" (encode call)

end Vive.Compiler.Coverage
