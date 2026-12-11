-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ProofReport
import Vive.Core.Check.Capabilities
import Vive.Core.Reference.BankLifetime.Reader
import Vive.Core.Reference.BankLifetime.Birth.Plan
import Vive.Core.Reference.BankLifetime.Unsaved.Analysis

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

private def introduced (via : String) :=
  ["Birth." ++ via,"Birth.Session.schedule","Birth.agrees","Birth.Session.through","Birth.Session.expired"]

private def matching := "A matching retained locator identifies the owner token, array and in-bounds offset in the physical row of the selected frame"
private def continuous := "Any two successful observations of the same locator imply continuous backing by one token at every intervening cut. The extent at the cut lies between the two observed lengths"

private def setup := ["A successful Reference schedule initialized by Scheduler.boot with the declared input arity. Argument banks start at zero and private names at 2^63. The root arity fits in the argument bank range",
  "The observations supply the same realm and retained locator. Access permissions come from the selected instruction"]
private def entryLayout := "Entry occupancy and layouts are as declared"

private def namedProofs (terms : List String) := (["has_iff","capture_iff","Locates.holds"] ++ terms).map
  ("Vive.Core.Reference.BankLifetime." ++ ·)

private def introductions (via : String) : JsonOutput.Value :=
  proved (namedProofs (introduced via))
    [matching,continuous,"If a previously observed locator no longer names its token in any resident slot, it fails throughout every later successful prefix"]
    (setup ++ [entryLayout])

private def birth? : Workers graph root → Option String
  | .ordinary c => if decide (Birth.Supports graph c.proc) then some "ordinary" else none
  | .unwind c => if decide (Birth.Supports graph c.proc) then some "unwind" else none

private def acceptedLocators (checks : EntryChecks graph root) (q : CheckedProc) (via : Option String) : JsonOutput.Value :=
  let startsEmpty := decide (ClosedInputs graph.records q.decl)
  let supplement := if startsEmpty then none else checks.tree.bind fun checked => checked.toOption.bind birth?
  let beforeSave := !startsEmpty && supplement.isNone && via.isNone && decide (Unsaved.BeforeSave q)
  let providers := graph.procs.any (·.decl.nativeLeaf.isSome)
  let proof := match via with
    | none => ["Linked.Certificate.prefix","Linked.Tracked.observations"] ++
        (if startsEmpty then ["Linked.Tracked.continuous","Linked.Session.through","Linked.Covered.outputIdentity"] else [])
    | some base => ["Linked.Typed." ++ base,"Linked.Typed.Recorded.schedule","Linked.Typed.Recorded.observations"] ++
        (if startsEmpty then ["Linked.Typed.Recorded.continuous"] else [])
  let rest := if beforeSave then ["Unsaved.restore","Unsaved.BeforeSave.prefix","Unsaved.State.through"] else ["imported","Table.Flow.continuous"]
  let proofs := ["Table.Flow.retired"] ++ proof ++
    (if startsEmpty then ["ClosedInputs.ready"] else (supplement.map introduced).getD rest) ++
    (if providers then [] else ["Linked.Compatible.localOnly"])
  let facts := [matching,
    "Each successful scheduler prefix has distinct bank names across active workers, parked callers and ordinary returns. Calls and forks transfer their argument banks and issue disjoint private names",
    "Once the named bank occupies a vacant slot with its cursor past the observed generation, the locator fails in every bank throughout all later successful prefixes"] ++
    if startsEmpty || supplement.isSome || beforeSave then [continuous]
    else
      ["Two successful observations of the same locator imply continuous backing by one token if the earlier bank cursor has passed its generation or the later cursor is still at that generation",
       "The only possible ambiguity starts at a direct owner supplied at entry with epoch and cursor zero. The same epoch can name the bank's first issued allocation once the cursor advances"]
  let assumptions := setup ++
    (if supplement.isSome then [entryLayout] else []) ++
    (if via.isSome then ["Entry occupancy and layouts are as declared. Provider replies satisfy the declared contract on typed requests"] else []) ++
    (if startsEmpty then ["Typed input layouts and occupancy ensure all direct word-array owners are issued by the scheduler"] else []) ++
    (if providers then ["When a provider returns a direct word-array owner in a parameter, the same incoming parameter carried its token with an equal or smaller extent"] else [])
  (if providers then conditional else proved) (namedProofs proofs) facts assumptions

private def locatorReport (graph : Checked) (root : String) (checks : EntryChecks graph root) : JsonOutput.Value :=
  match Linked.certify graph root with
  | .ok c => acceptedLocators checks c.root none
  | .error original =>
    match checks.tree with
    | some (.ok w) =>
      match Linked.certify graph root (Linked.Typed.rule graph) with
      | .error e =>
        match birth? w with
        | some via => introductions via
        | none => unsupported graph e.procedure e.pc e.reason
      | .ok c =>
        let via := match w with | .ordinary _ => "ordinary" | .unwind _ => "unwind"
        acceptedLocators checks c.root (some via)
    | _ => unsupported graph original.procedure original.pc original.reason

def retainedLocators (graph : Checked) (root : String) (checks : EntryChecks graph root := {}) :=
  if locatorGraph graph then [("retainedLocators",locatorReport graph root checks)] else []

end Vive.Compiler.Coverage
