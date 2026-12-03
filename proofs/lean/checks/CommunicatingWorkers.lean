-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Concurrency.Communication
import Vive.Compiler.Inspect
import Vive.Compiler.Load

/-! The writer publishes seven generations. The reader polls the
    first release and observes its full (larger than uint64) value.
    The second selector spends ten extra turns polling. -/
open Vive.Core Reference
open ViveProofs.Concurrency.Communication
open ViveProofs.Concurrency.Interference (Source)
open FrameOccupancy.Composition (Inputs)

private def publication (e : Source) (ts : List Nat) : Bool :=
  match e.run ts with
  | .ok (.returned (.returned true slots) held _,_) =>
    held.2.1.any (·.value == 18446744073709551617) && (readArg slots (.reg 0)).toOption == some 7
  | _ => false

private def timings (p : Checked) (q : CheckedProc) :=
  let e := Source.entry p {} {} q (Array.replicate q.decl.args.length none) {}
  let fast := List.replicate 23 0
  let slow := List.replicate 12 1 ++ List.range 21
  publication e fast && publication e slow && count e fast == 23 && count e slow == 23 && e.time slow == 33

private def Claim (files : Vive.Source.Files) :=
  ∃ p g q limit, Vive.Compiler.fromFiles files = .ok p ∧ p.reachable "main" = .ok g ∧
    g.declineAssembly.findProc? "main" = some q ∧ timings g.declineAssembly q ∧
    ∀ cfg policy args m, Inputs g.records q.decl args → Converges (Source.entry g.declineAssembly cfg policy q args m) limit

private def prove (files : Vive.Source.Files) : Result (PLift (Claim files)) :=
  match compiled : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p =>
    match reached : p.reachable "main" with
    | .error why => .error why
    | .ok g => do
      let s := g.declineAssembly
      let c ← certify (Vive.Compiler.Inspect.declarations s) s "main"
      let some b := c.network.budget? | throw "expected bounded publication"
      if match_ : timings s c.scope.proc then
        return ⟨p,g,c.scope.proc,b.fuel,compiled,reached,c.scope.resolved,match_,fun _ _ _ _ args => c.converges b args⟩
      throw "unexpected publication timing or value"

run_cmd
  let files ← Vive.Source.load "../../core/bench/native/publication.vive"
  discard <| IO.ofExcept (prove files)
