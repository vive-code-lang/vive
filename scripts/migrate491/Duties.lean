-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Reports

open Lean Vive.Surface

/-- Read the duties at the original statement heads, including inline arms. -/
def Migration.owners (parsed : ParsedModule) (env : TypeEnv) (plans : Ownership.Plans) : Json :=
  Json.mkObj <| plans.toList.map fun (name, plan) =>
    let entries := plan.entries.toList.map fun (site, duties) =>
      let held := duties.reverse.filterMap fun (d : Ownership.Duty) => do
        guard (!d.retained && env.isLinear d.ty && !env.isPending d.ty)
        return (d.source.text, d.ty.spelling, d.policy.map Ownership.FailurePolicy.spelling)
      let key := (parsed.statementHeads[site]?.map (fun (t : Vive.Surface.Token) => (t.line, t.column))).getD site
      (key, held)
    (name, toJson entries)
