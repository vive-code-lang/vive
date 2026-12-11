-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Program

/-! The public typing verdict decides the existence of an implicit
    annotation for the selected graph and its inferred call frame. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

private theorem status (r : Typing.CheckResult graph name) :
    field? (typingReport graph name r) "status" =
      some (.string (if r.isOk then "proved" else "unsupported")) := by
  cases r <;> rfl

private theorem status_iff (g : Checked) (n : String) :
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
    simp [status_iff]

theorem IssuedClaims.typingReport (h : IssuedClaims p e d brief output i) :
    h.rows.lookup "typing" =
      some (Coverage.typingReport h.graph h.target.decl.name (Typing.certify h.graph h.target.decl.name)) := by
  have property : Result.Ensures (fun rows => rows.lookup "typing" =
      some (Coverage.typingReport h.graph h.target.decl.name (Typing.certify h.graph h.target.decl.name)))
      (proofRows p h.graph (e.reader p) d h.named h.target) := by
    simp only [proofRows,ensures_if,Result.ensures_bind,Result.ensures_pure]
    repeat' first | rfl | constructor | intro h'
  unfold Result.Ensures at property
  exact property _ h.read

theorem IssuedClaims.typing_iff (h : IssuedClaims p e d brief output i) :
    verdictAt? output i "typing" = some (.string "proved") ↔
      ∃ n, Typing.Implicit h.graph h.target.decl.name (CallFrame.infer h.graph) n := by
  rw [h.verdict,verdict?,h.typingReport]
  exact status_iff _ _

end Vive.Compiler.Coverage
