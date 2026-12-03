-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Active

/-!
# Calls completed during a prefix

A completed helper contributes its public response tree and exact
resumption state. Both directions use the local typed prefix at
the call site, including for a nested retained invocation.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

variable {g : Checked} {ctx : Session g σ} {p : Program}

theorem received (family : Family p g) (past : Running ctx q args pc s m h prior)
    (fetch : q.code[pc]? = some (.step (.call name ts slots ws) y z))
    (prep : prepareCall s slots ws = .ok (some (actual,parents)))
    (reply : Response ctx name actual m h bit raw n k tree) :
    ProducesTree p (p.environment ctx) name actual m h bit (p.publicSlots name raw) n k (p.nested name tree) := by
  cases reply with
  | native hit leaf answer =>
    rw [Program.nested_external]
    exact ⟨_,.external (family.outside hit leaf) ⟨_,.native hit leaf answer,rfl⟩⟩
  | worker found local_ run =>
    obtain ⟨_,seen,detail⟩ := run
    cases dec : p.definition name
    · simp only [Program.nested,dec,Option.isSome_none,Bool.false_eq_true,if_false]
      exact ⟨_,.external dec ⟨_,.worker found local_ seen.execution,rfl⟩⟩
    · simp only [Program.nested,dec,Option.isSome_some,if_true]
      obtain ⟨member⟩ := family.local_ found (by simp [dec])
      exact family.backwardTree detail rfl member (past.child fetch prep found local_)

theorem supplied (family : Family p g) (past : Running ctx q args pc s m h prior)
    (fetch : q.code[pc]? = some (.step (.call name ts slots ws) y z))
    (prep : prepareCall s slots ws = .ok (some (actual,parents))) (found : Machine.findProc g name = .ok target)
    (run : ProducesTree p (p.environment ctx) name actual m h bit result n k tree) :
    ∃ raw body, Response ctx name actual m h bit raw n k body ∧ p.publicSlots name raw = result ∧ p.nested name body = tree := by
  obtain ⟨_,info⟩ := run
  exact family.suppliesTree found info
    (fun member => family.forwardTree info member (past.child fetch prep found member.internal) rfl)

theorem Response.find (reply : Response ctx name args m h bit result n k tree) : ∃ q, Machine.findProc g name = .ok q := by
  cases reply with
  | native hit _ _ | worker hit _ _ => exact ⟨_,hit⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
