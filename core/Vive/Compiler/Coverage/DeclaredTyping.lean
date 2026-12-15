-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Declarations
import Vive.Core.Typing

namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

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
