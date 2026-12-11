-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport.Claims
import Vive.Core.CallEffects.Hop
import Vive.Core.Reference.Provider.Calls.Check

/-! The compiler's static call restrictions and their consequences
    for a resolved graph under Reference execution. -/
namespace Vive.Compiler.Coverage

open Core ProofReport JsonOutput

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

def policyKey : Core.CallPolicy → String
  | .concurrent => "workerSafety"
  | .isolated => "isolation"
  | .noFault => "noFault"

def policyHop (hop : CallRestrictions.Hop) : Value :=
  let d := hop.worker.decl
  let pc := hop.pc
  let row := pc.bind fun i => d.body[i]?
  object [("kind",encode (if pc.isSome then "call" else "callback")),("procedure",encode d.name),
    ("sourceName",encode d.sourceName),("pc",encode pc),("location",encode (row.elim d.location (·.location))),
    ("instruction",encode (row.map (·.words))),("callee",encode hop.child.name)]

def policyDetail (kind : Core.CallPolicy) (d : Proc) (steps : List CallRestrictions.Hop) (why : PolicyViolation) :=
  let issue := failureAt d.name (some d) why.pc why.reason
  let route := withField issue "path" (encode (steps.map policyHop))
  withField (withField route "policy" (encode (policyKey kind))) "model" (encode "static feasible-call policy")

def policyRefuted (kind : Core.CallPolicy) (d : Proc) (steps : List CallRestrictions.Hop) (why : PolicyViolation) :=
  refutedAt (policyDetail kind d steps why) ["ViveProofs.Diagnostics.Policies.refuted"]
    ["A path of feasible call instructions or declared callbacks leads from the requested worker to a violation of the "
      ++ policyKey kind ++ " static policy"]
    ["Static feasibility uses the checked control-flow graph and the declared provider effects"]

def callPolicy (graph : Checked) (root : String) (policy : Core.CallPolicy) : Result JsonOutput.Value := do
  unless graph.procs.all (fun q => q.decl.params.isEmpty && !q.decl.isMethod) do
    return unsupported graph root none "call policy requires a concrete specialization"
  match derived : graph.callRestrictions [] policy with
  | .error why => .error why
  | .ok r => do
    if r.blocked.contains root then
      let some (d,steps,why) ← r.diagnostic graph policy ⟨root,[]⟩
        | return unsupported graph root none "excluded by the transitive call policy"
      return policyRefuted policy d steps why
    let kind := if policy == .isolated then "isolation" else "concurrent-call safety"
    let (names,claims) := (Reference.Provider.Calls.selectWith? root derived).elim ([],[]) consequences
    let closure := if graph.methods.isEmpty then "Vive.Core.Checked.callPolicy_closed" else "Vive.Core.Checked.restrictions_linked"
    return proved (closure :: names)
      (s!"Each reached procedure passes the local {kind} rule, and all its callee sites retain that permission" :: claims)
      ["Resolved checked graph, compiler-issued local exclusions and reachable call sites",
       "Declared provider effects and independently compiled worker summaries"]

end Vive.Compiler.Coverage
