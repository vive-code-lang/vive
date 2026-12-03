-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Prefix.Realize
import Vive.Compiler.Correspondence.Tasks.Prefix.Source

/-! S-TASK-002. Independently read a mutable task scope from the
    checked Surface declaration. Compare the domain and window
    guards and the supplied pivots with a symbolic execution of
    the selected caller. Validate the entire launch tree against
    the worker identities and argument positions in that scope. -/
namespace Vive.Compiler.Correspondence.Tasks.Prefix
open Core Reference

structure Certificate (c : Expression.Source) (p : Checked) (entry : String) where
  plan : Plan
  lexical : request c = .ok plan
  body : Interleaving.Body p entry
  caller : Setup plan p body.proc

def certify [DecidableEq Instr] (c : Expression.Source) (p : Checked) (entry : String) :
    Result (Certificate c p entry) :=
  match eq : request c with
  | .error why => .error why
  | .ok s => do
    let body ← Partition.ordinary p entry
    return ⟨s,eq,body,←setup s p body.proc⟩

open Interleaving.Schedule (run)
open Interleaving.Execution (start)
open Interleaving (noGrants)

/-- For the source plan, a failed check returns false in the caller.
    Passing every check allows the schedule that opens all gates
    before visiting their children. Each lexical window reaches the
    named worker with the exact authored scalars. Each byte belongs
    to exactly one such window. -/
theorem Certificate.dispatch (cert : Certificate c p entry)
    (args : Provided v cert.body.proc cert.plan.inputs cert.plan.root slots)
    (size : v.base.length < UInt64.size) (permit : policy.admitParallel) :
    let begin_ := start cert.body.proc slots banks
    if cert.plan.fits v then
      ∃ n t w, run p cfg policy begin_ world (List.replicate n 0) = .ok (t,w) ∧
        cert.plan.issued v t ∧ w.memory = world.memory
    else
      ∃ n out, run p cfg policy begin_ world (List.replicate n 0) =
        .ok (.returned (.returned false out) noGrants banks,world) := by
  dsimp only
  split <;> rename_i fits
  · exact cert.caller.realizes args fits size permit
  · exact cert.caller.refuses args (Bool.eq_false_iff.mpr fits)

end Vive.Compiler.Correspondence.Tasks.Prefix
