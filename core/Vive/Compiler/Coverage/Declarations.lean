-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Certificate
import Vive.Compiler.ProofReport.Claims
import Vive.Compiler.ProofReport.Fields

/-! The typing verdict for a checked graph, before or after selecting
    concrete instances. Its equivalence does not depend on other readers. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

def typingReport (graph : Checked) (root : String) (proof : Typing.CheckResult graph root) : Value :=
  match proof with
  | .error e => unsupported graph e.procedure e.pc e.reason
  | .ok _ => proved
    ["Vive.Core.Typing.check_iff","Vive.Core.Typing.certify_iff",
     "Vive.Core.Typing.reconstruct_iff","Vive.Core.Typing.selected_exit","Vive.Core.Typing.certified_masks","Vive.Core.Typing.Masks.admitted_order",
     "Vive.Core.Typing.Reconstruction.agrees_iff","Vive.Core.CallFrame.checks_iff","Vive.Core.CallFrame.discovered","Vive.Core.CallFrame.infer_iff",
     "Vive.Core.Typing.certified_sites","Vive.Core.Typing.certified_minimal","Vive.Core.Typing.certified_grants",
     "Vive.Core.Typing.Flow.solution_iff","Vive.Core.Typing.certified_procedure",
     "Vive.Core.Typing.Authority.infer_iff","Vive.Core.Typing.contracts_terminate",
     "Vive.Core.Typing.Nominals.admits_iff","Vive.Core.Typing.reachable_typed",
     "Vive.Core.Typing.checked_call","Vive.Core.Typing.checked_return","Vive.Core.Typing.checked_fill",
     "Vive.Core.Check.validType_iff","Vive.Core.CoveredBy.check_iff"]
    ["The terminating checker accepts exactly the explicitly annotated graphs satisfying its rules",
     "Call preservation is greatest on the demanded inputs and exits that have inspectable bodies",
     "For the selected preservation plan, certification succeeds exactly when the implicit typing rules have a solution",
     "Reconstruction decides existence even without occupancy and cleanup annotations. The supplied masks agree with the inferred contexts",
     "The inferred flow table of each body is least among all well-scoped solutions, including every explicitly typed assignment",
     "Reached instructions, calls and returns have compatible occupancy, loan, grant and structural permission contexts"]
    ["Resolved types, layouts and primitive contracts", "Open generic requirements, imported signatures and provider contracts",
     "Implicit contexts follow from the entries. Explicit checking can accept weaker annotations that agree with different occupancy masks"]

/-- Validate every allocated declaration once, including open generics.
    Per-export reports also check the graph after instance selection. -/
def declaredTyping (graph : Checked) : Value :=
  let bodies := graph.procs.filter Typing.body
  let verdict := match bodies.head? with
    | none => object [("status",encode "no bodies")]
    | some first => typingReport graph first.decl.name (Typing.certify graph first.decl.name)
  object [("bodies",encode bodies.length),("typing",verdict)]

private theorem status (r : Typing.CheckResult graph name) :
    field? (typingReport graph name r) "status" =
      some (.string (if r.isOk then "proved" else "unsupported")) := by
  cases r <;> rfl

theorem typingReport_iff (g : Checked) (n : String) :
    field? (typingReport g n (Typing.certify g n)) "status" = some (.string "proved") ↔
      ∃ t, Typing.Implicit g n (CallFrame.infer g) t := by
  rw [status,← Typing.certify_iff]
  cases (Typing.certify g n).isOk <;> simp

/-- The declaration query uses the first body as its root and checks the
    original graph. A file without bodies receives no positive verdict. -/
theorem declaredTyping_iff (g : Checked) :
    (field? (declaredTyping g) "typing").bind (field? · "status") = some (.string "proved") ↔
      ∃ q, (g.procs.filter Typing.body).head? = some q ∧ ∃ t, Typing.Implicit g q.decl.name (CallFrame.infer g) t := by
  unfold declaredTyping
  dsimp only
  cases (g.procs.filter Typing.body).head? with
  | none =>
    change (some (JsonOutput.Value.string "no bodies") = some (.string "proved")) ↔ _
    simp
  | some q =>
    change field? (typingReport g q.decl.name (Typing.certify g q.decl.name)) "status" = some (.string "proved") ↔ _
    simp [typingReport_iff]

end Vive.Compiler.Coverage
