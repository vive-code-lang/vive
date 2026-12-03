-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Reference.BankLifetime.Certificate

namespace Vive.Compiler.Coverage
open Core ProofReport Reference.BankLifetime

private def observesOwners (q : CheckedProc) :=
  q.decl.slots.any (·.ty == Ty.owner) || q.code.any fun
    | .step (.alloc ..) .. | .step (.fromWords ..) .. | .step (.bank (.views ..)) .. | .step (.bank (.copy ..)) .. => true
    | _ => false

/-- Report the bank observer for graphs with a scheduling construct
    and a position or an instruction for a direct word-array owner. -/
def locatorGraph (p : Checked) :=
  p.procs.any observesOwners && p.procs.any (fun q =>
    Capabilities.usesSchedule q || q.code.any (· matches .step .joinStart ..))

private def locatorReport (graph : Checked) (root : String) : JsonOutput.Value :=
  match Linked.certify graph root with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok c =>
    let ns := "Vive.Core.Reference.BankLifetime."
    let startsEmpty := decide (ClosedInputs graph.records c.root.decl)
    let providers := graph.procs.any (·.decl.nativeLeaf.isSome)
    let proofs := ["has_iff","capture_iff","Locates.holds","Linked.Certificate.prefix","Linked.Tracked.observations",
      "Table.Flow.retired"] ++
      (if startsEmpty then ["ClosedInputs.ready","Linked.Tracked.continuous","Linked.Session.through",
        "Linked.Covered.outputIdentity"] else ["imported","Table.Flow.continuous"]) ++
      (if providers then [] else ["Linked.Compatible.localOnly"])
    let facts := ["A matching retained locator identifies the owner token, array and in-bounds offset in the physical row of the selected frame",
      "Each successful scheduler prefix has distinct bank names across active workers, parked callers and ordinary returns. Calls and forks transfer their argument banks and issue disjoint private names",
      "After an issued generation's backing slot is cleared, the locator fails in every bank throughout all later successful prefixes"] ++
      if startsEmpty then
        ["Any two successful observations of the same locator imply continuous backing by one token at every intervening cut. The extent at the cut lies between the two observed lengths"]
      else
        ["Two successful observations of the same locator imply continuous backing by one token if the earlier bank cursor has passed its generation or the later cursor is still at that generation",
         "The only possible ambiguity starts at a direct owner supplied at entry with epoch and cursor zero. The same epoch can name the bank's first issued allocation once the cursor advances"]
    let assumptions := ["A successful Reference schedule initialized by Scheduler.boot with the declared input arity. Argument banks start at zero and private names at 2^63. The root arity fits in the argument bank range",
      "The observations supply the same realm and retained locator. Access permissions come from the selected instruction"] ++
      (if startsEmpty then ["Typed input layouts and occupancy ensure all direct word-array owners are issued by the scheduler"] else []) ++
      (if providers then ["When a provider returns a direct word-array owner in a parameter, the same incoming parameter carried its token with an equal or smaller extent"] else [])
    (if providers then conditional else proved) (proofs.map (ns ++ ·)) facts assumptions

def retainedLocators (graph : Checked) (root : String) :=
  if locatorGraph graph then [("retainedLocators",locatorReport graph root)] else []

end Vive.Compiler.Coverage
