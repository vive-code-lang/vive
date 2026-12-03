-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Result.Lists
import Vive.Core.Typing.Operands

/-! A nested position belongs to the payload being opened. A paired
    position is selected by field index from the declared record.
    Its index lies in the actuals when those have the declared arity. -/

namespace Vive.Core.Check.Flow

open Result

private theorem argumentCount (shape : Typing.Shape g (.unpack src fields))
    (nominal : g.ty src = .named n args) (found : g.record n = some r) :
    r.fields.length = fields.length := by
  have same := shape.2
  rw [nominal] at same
  change ((g.record n).bind fun r => do
    guard (r.cases.isEmpty && r.canOpenFrom (some g.caller.origin))
    return (r.fieldsAt args).map (·.ty)) = some (fields.map g.ty) at same
  rw [found] at same
  simp at same
  obtain ⟨_,_,same⟩ := Option.bind_eq_some.mp same
  have names := congrArg List.length (Option.some.inj same)
  simpa [Record.fieldsAt] using names

theorem nested_member (hit : nestedPositions p d s wrapper root fields = .ok positions) (h : e ∈ positions) :
    e.1 ∈ fields := by
  unfold nestedPositions at hit
  simp only at hit
  split at hit
  · cases Except.ok.inj hit; contradiction
  simp only [pure_bind] at hit
  split at hit <;> try contradiction
  obtain ⟨_,_,hit⟩ := bind_ok hit
  obtain ⟨i,hi,done⟩ := mapM_produced hit h
  have member := (List.mem_filter.mp hi).1
  repeat' first
    | obtain ⟨_,_,done⟩ := bind_ok done
    | simp only at done
    | split at done
    | contradiction
  all_goals cases Except.ok.inj done; exact member

private theorem found_index (hit : List.findIdx? f xs = some i) : i < xs.length := by
  rw [List.findIdx?_eq_guard_findIdx_lt] at hit
  unfold Option.guard at hit
  split at hit <;> try contradiction
  cases Option.some.inj hit
  assumption

private theorem pair_indices {r : Record} (hit : r.pairIndices? = some (a,b)) :
    r.pairedFields.isSome ∧ a < r.fields.length ∧ b < r.fields.length := by
  unfold Record.pairIndices? at hit
  simp [Option.bind_eq_some] at hit
  obtain ⟨_,_,declared,_,left,right⟩ := hit
  exact ⟨by simp [declared],found_index left,found_index right⟩

private theorem bound {r : Record} (hit : r.productBindings a b = some roles) (h : e ∈ roles) :
    r.pairedFields.isSome ∧ e.1 < r.fields.length := by
  obtain ⟨⟨i,j⟩,ix,ok⟩ := Option.bind_eq_some.mp hit
  cases Option.some.inj ok
  obtain ⟨declared,l,k⟩ := pair_indices ix
  refine ⟨declared,?_⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact l
  cases List.mem_singleton.mp h
  exact k

/-- In a well-shaped unpack, every declared role uses the original
    field index and its exact view, in declaration order. -/
theorem typed_pair_lookup (shape : Typing.Shape g (.unpack src fields))
    (nominal : g.ty src = .named n args) (found : g.record n = some r)
    (roles : r.productBindings a b = some names) (role : e ∈ names) :
    pairedField? d fields e.1 = ((slotAt d fields[e.1]!).exactRoot?).map (fields[e.1]!,·) := by
  have lt := (bound roles role).2
  rw [argumentCount shape nominal found] at lt
  rw [pairedField?, getElem!_pos fields e.1 lt, getElem?_pos fields e.1 lt]
  simp
  cases (slotAt d fields[e.1]).exactRoot? <;> rfl

theorem paired_member (hit : pairedMembers p d wrapper left right fields = .ok positions) (h : e ∈ positions) :
    e.1 ∈ fields := by
  unfold pairedMembers at hit
  split at hit <;> try contradiction
  obtain ⟨r,_,hit⟩ := bind_ok hit
  split at hit <;> try contradiction
  obtain ⟨⟨i,root⟩,_,done⟩ := mapM_produced hit h
  dsimp only at done
  split at done <;> try contradiction
  rename_i member view issued
  have exists_ : fields[i]? = some member := by
    unfold pairedField? at issued
    simp [Option.bind_eq_some] at issued
    exact issued.1
  repeat' first
    | obtain ⟨_,_,done⟩ := bind_ok done
    | simp only at done
    | split at done
    | contradiction
  cases Except.ok.inj done
  exact List.mem_of_getElem? exists_

end Vive.Core.Check.Flow
