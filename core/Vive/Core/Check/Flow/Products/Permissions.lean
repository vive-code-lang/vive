-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Transfer
import Vive.Core.Typing.Positions.Step

/-! The raw transfer establishes availability of taken operands and
    the obligations for clears. SSA preserves these location operands. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

open AccessFacts (simple grouped Unpartitioned Reuse)
open Typing (operands changes changes_roles editing group take_edit Available HasOperands)
variable {g : Env} {c : TransferScope} {s : Live} {op : Op} {r : ReadMap} {i : Nat}

private theorem take_iff : (.take,i) ∈ (operands op).1 ↔ (i,.maybeScalar) ∈ changes op (fun _ => .live) .maybeScalar := by
  refine ⟨take_edit,fun edits => ?_⟩
  rw [changes_roles] at edits
  obtain ⟨⟨r,j⟩,mem,eq⟩ := List.mem_filterMap.mp edits
  cases r <;> cases eq; exact mem

private theorem clear_iff : (.clear,i) ∈ (operands op).1 ↔ (i,.vacant) ∈ changes op (fun _ => .live) .maybeScalar := by
  rw [changes_roles]
  constructor
  · intro hit; exact List.mem_filterMap.mpr ⟨_,hit,rfl⟩
  intro edits
  obtain ⟨⟨r,j⟩,mem,eq⟩ := List.mem_filterMap.mp edits
  cases r <;> cases eq; exact mem

private theorem take_known (port : (.take,i) ∈ (operands op).1) : simple op ∨ grouped op := by
  by_cases choose : simple op
  · exact .inl choose
  have edit := take_edit port
  unfold simple at choose
  split at choose <;> first | contradiction | exact .inr rfl | skip
  all_goals delta_facts at edit
  all_goals try simp [group] at edit
  all_goals rename_i b; cases b <;> simp at edit

private theorem clear_known (port : (.clear,i) ∈ (operands op).1) : simple op ∨ ∃ ids, op = .endLoans ids := by
  by_cases choose : simple op
  · exact .inl choose
  have edit := clear_iff.mp port
  unfold simple at choose
  split at choose <;> first | contradiction | exact .inr ⟨_,rfl⟩ | skip
  all_goals delta_facts at edit
  all_goals try simp [group] at edit
  all_goals rename_i b; cases b <;> simp at edit

private theorem Matched.unpartitioned (h : Matched c g) (no : Typing.partitioned g (r.operation op) = false) :
    Unpartitioned c op := by
  unfold Unpartitioned
  split <;> try trivial
  all_goals rw [locations r (by rfl)] at no; rw [h.places]; exact no

theorem Matched.take (h : Matched c g) (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out)
    (port : (.take,i) ∈ (operands (r.operation op)).1) : Typing.partitioned g (r.operation op) ∨ Available s i := by
  by_cases home : Typing.partitioned g (r.operation op)
  · exact .inl home
  right
  have raw : (.take,i) ∈ (operands op).1 := by rwa [take_iff,Typing.changes_remap,←take_iff] at port
  have queries : AccessFacts.Queries c s op := by
    rcases take_known raw with simple_ | group_
    · have duty := AccessFacts.primitive (c:=c) (s:=s) (pc:=pc) simple_
      unfold Ensures at duty
      exact duty _ ran
    exact AccessFacts.grouped_unpartitioned group_ (h.unpartitioned (Bool.eq_false_iff.mpr home)) ran
  exact (queries.operands.2 _ raw).2.available

theorem clear (reuse : Reuse c g) (types : HasOperands g (r.operation op))
    (ran : transfer c pc (SlotState.hasLoan s) s op = .ok out)
    (port : (.clear,i) ∈ (operands (r.operation op)).1) :
    Available (Typing.result g s (r.operation op) true) i ∨ Typing.forgettable (g.slot i) := by
  have raw : (.clear,i) ∈ (operands op).1 := by rwa [clear_iff,Typing.changes_remap,←clear_iff] at port
  rcases clear_known raw with one | ⟨ids,rfl⟩
  · have duty := AccessFacts.primitive (c:=c) (s:=s) (pc:=pc) one
    unfold Ensures at duty
    have query : AccessFacts.Queries c s op := duty _ ran
    exact .inr (reuse i (types.2.1 _ port) (query.operands.2 _ raw).1)
  have same : r.operation (.endLoans ids) = .endLoans ids := by
    simp [ReadMap.operation,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id,ReadMap.operand]
    exact List.map_id _
  rw [same]
  exact .inl (AccessFacts.available_end ran i (Typing.end_member raw)).available

end Vive.Core.Check.Flow.Product
