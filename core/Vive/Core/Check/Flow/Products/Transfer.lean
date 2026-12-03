-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.CaseOutput
import Vive.Core.Check.Flow.Products.UnpackOutput
import Vive.Core.Check.Flow.Variadic

/-! The exact successful frame, refusal frame and origins issued
    by the four product and sum operations. SSA preserves their
    operands because each identifies a storage location. -/
namespace Vive.Core.Check.Flow.Product

open Typing (Env PairRoles HasOperands)
open AccessFacts (Reuse Unplaced Guarded)

def composite : Op → Bool
  | .pack .. | .unpack .. | .inject .. | .caseOf .. => true
  | _ => false

theorem mapped (r : ReadMap) (op : Op) : composite (r.operation op) = composite op := by
  cases op <;> try rfl
  case destination o | object o | host o | protocol o | bank o => cases o <;> rfl

theorem locations (r : ReadMap) (h : composite op) : r.operation op = op := by
  unfold composite at h
  split at h <;> try contradiction
  case' h_4 _ _ _ loan => cases loan
  all_goals
    simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand]
    exact List.map_id _

theorem Matched.output (h : Matched c g) (schema : Schema g) (roles : PairRoles g.records) (one : composite op)
    (types : HasOperands g op) (ran : transfer c pc blocked s op = .ok out) : Output g s op out := by
  unfold composite at one
  split at one
  · exact h.pack_out schema types ran
  · exact h.unpack_out schema roles types ran
  · exact h.inject_out schema types ran
  · rename_i src tag fields loan
    cases loan
    · exact h.case_out schema roles types ran
    exact h.inspect_out ran
  contradiction

theorem Matched.reads (h : Matched c g) (schema : Schema g) (roles : PairRoles g.records)
    (flat : Unplaced c) (reuse : Reuse c g) (width : s.size = g.slots.size)
    (one : composite op) (types : HasOperands g op) (duty : Typing.Obligations g s op)
    (guards : Guarded g op) (sep : Typing.Separates g s op)
    (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out) : Typing.Reads g s op := by
  have grouped : AccessFacts.grouped op := by unfold composite at one; split at one <;> first | contradiction | rfl
  have restore_ : Typing.restoresOctets op = false := by unfold composite at one; split at one <;> first | contradiction | rfl
  have coverage := (h.output schema roles one types ran).2
  exact AccessFacts.checked_reads ran (AccessFacts.grouped_queries grouped flat ran) duty restore_ coverage
    reuse width (fun i => (h.ty i).symm) types guards sep

end Vive.Core.Check.Flow.Product
