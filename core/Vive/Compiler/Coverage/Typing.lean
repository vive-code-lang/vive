-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.DeclaredTyping
import Vive.Compiler.Coverage.Program

/-! The public typing verdict decides the existence of an implicit
    annotation for the selected graph and its inferred call frame. -/
namespace Vive.Compiler.Coverage
open Core JsonOutput ProofReport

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
  exact Coverage.typingReport_iff _ _

end Vive.Compiler.Coverage
