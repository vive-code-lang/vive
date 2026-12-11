-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.CallEffects.Restrictions
import Vive.Core.Instantiation.Callees

/-! Reconstruct a path to the local violation behind a rejected call. -/
namespace Vive.Core

namespace CallRestrictions

/-- A feasible edge retained when explaining a rejected call. The
    worker and its instantiated types identify the parent body. -/
structure Hop where
  worker : CheckedProc
  caller : ProcInstance
  child : ProcInstance

abbrev Diagnostic := Proc × List Hop × PolicyViolation
abbrev Witness := Proc × List String × PolicyViolation
abbrev Pending := List (ProcInstance × List Hop)

def Diagnostic.witness : Diagnostic → Witness
  | (d,hops,issue) => (d,hops.map (·.worker.decl.sourceName) ++ [d.sourceName],issue)

def advance (r : CallRestrictions) (worker : CheckedProc) (caller : ProcInstance) (parents : List Hop)
    (next : List ProcInstance) (rest : Pending) :=
  next.foldr (fun child pending =>
    if r.callEffect child.name child.types == .excluded then (child,⟨worker,caller,child⟩::parents)::pending
    else pending) rest

def search (r : CallRestrictions) (methods : MethodTable) (policy : CallPolicy) (procs : Std.HashMap String CheckedProc)
    (pending : Pending) (seen : Std.HashSet ProcInstance) : Option (Result Diagnostic) :=
  match pending with
  | [] => none
  | (req,parents)::rest =>
    let i := (methods.select req).toOption.getD req
    if seen.contains i then search r methods policy procs rest seen
    else
      let seen := seen.insert i
      match procs[i.name]? with
      | none => search r methods policy procs rest seen
      | some q =>
        match q.violation? policy r.nativeTypes with
        | .error err => some (.error err)
        | .ok (some why) => some (.ok (q.decl,parents.reverse,why))
        | .ok none =>
          match q.calleesAt i.types with
          | .error err => some (.error err)
          | .ok children => search r methods policy procs (r.advance q i parents children rest) seen
partial_fixpoint

/-- On refusal, follow only the selected edges to the first excluded body.
    Successful queries never construct a path or store diagnostic strings. -/
def diagnostic (r : CallRestrictions) (p : Checked) (policy : CallPolicy) (first : ProcInstance) : Result (Option Diagnostic) :=
  match r.search p.methods policy p.proceduresByName [(first,[])] {} with
  | none => .ok none
  | some result => result.map some

def witness (r : CallRestrictions) (p : Checked) (policy : CallPolicy) (first : ProcInstance) : Result (Option Witness) := do
  return (← r.diagnostic p policy first).map Diagnostic.witness

end CallRestrictions

def CallRestrictions.explain (r : CallRestrictions) (p : Checked) (policy : CallPolicy)
    (first : ProcInstance) : Result String := do
  let some (d,path,why) ← r.witness p policy first | return ""
  let location := why.pc.elim d.location fun i => d.body[i]!.location
  return s!" ({String.intercalate " → " path}, {why.reason} at {location})"

end Vive.Core
