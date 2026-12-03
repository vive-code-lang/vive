-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.Provider.Calls.Check

/-! The compiler's static call restrictions and their consequences
    for a resolved graph under Reference execution. -/
namespace Vive.Compiler.Coverage

open Core ProofReport

private def consequences {p : Checked} {kind : Core.CallPolicy} (plan : Reference.Provider.Calls.Selection p root kind) :
    List String × List String :=
  let ns := "Vive.Core.Reference.Provider.Calls."
  let specific := match kind with
    | .isolated => ["A reached native call targets an isolated, worker-safe linked import. Reached instructions exclude protocol observations, choices and nonblocking shared destinations"]
    | .concurrent => ["A reached native call targets a threadsafe provider or a worker-safe linked import"]
    | .noFault => []
  let ordinary := Reference.Provider.Calls.discharges p plan.restrictions
  let independent := kind == .isolated && Reference.Provider.Calls.unlinked p plan.restrictions
  let names := ["Selection.prefix_","reached_call","provider_granted","unaffected"] ++
    (if ordinary then ["Selection.ordinary"] else []) ++ (if independent then ["Selection.isolated"] else [])
  let facts := ["Every active body in a provider-backed Reference prefix retains permission. Its PC belongs to the feasible CFG, and each call is in the dependency inventory with its exact type arguments",
    "Changing provider replies outside the admitted inventory preserves exactly the executions and their outcomes"] ++ specific ++
    (if ordinary then ["Every completed provider-backed execution of the selected body returns on an ordinary exit"] else []) ++
    (if independent then ["For every provider, executions of the selected body correspond exactly to ordinary Reference runs and preserve the whole provider state"] else [])
  (names.map (ns ++ ·),facts)

def callPolicy (graph : Checked) (root : String) (policy : Core.CallPolicy) : Result JsonOutput.Value := do
  unless graph.methods.isEmpty && graph.procs.all (fun q => q.decl.params.isEmpty && !q.decl.isMethod) do
    return unsupported graph root none "call policy requires a concrete specialization"
  match derived : graph.callRestrictions [] policy with
  | .error why => .error why
  | .ok r => do
    if r.blocked.contains root then
      let some (d,_,why) ← r.witness graph policy ⟨root,[]⟩
        | return unsupported graph root none "excluded by the transitive call policy"
      return unsupported graph d.name why.pc why.reason
    let kind := if policy == .isolated then "isolation" else "concurrent-call safety"
    let (names,claims) := (Reference.Provider.Calls.selectWith? root derived).elim ([],[]) consequences
    return proved ("Vive.Core.Checked.callPolicy_closed" :: names)
      (s!"Each reached procedure passes the local {kind} rule, and all its callee sites retain that permission" :: claims)
      ["Resolved checked graph, compiler-issued local exclusions and reachable call sites",
       "Declared provider effects and independently compiled worker summaries"]

end Vive.Compiler.Coverage
