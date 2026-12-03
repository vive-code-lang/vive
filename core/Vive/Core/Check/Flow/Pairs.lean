-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.Result.Lists
import Vive.Core.Typing.Operands
import Vive.Core.Check.Names

/-! A nested position belongs to the payload being opened. A paired
    position is selected by field index from the declared record.
    Its index lies in the actuals when those have the declared arity. -/

namespace Vive.Core.Check.Flow

open Result

def Arity (p : Program) (d : Proc) (src : Nat) (fields : List Nat) :=
  ∀ name args r, (slotAt d src).ty = .named name args → findRecord p name = .ok r →
    r.pairedFields.isSome → r.fields.length ≤ fields.length

def Paired (c : TransferScope) : Op → Prop
  | .unpack src fields => Arity c.program c.decl src fields
  | _ => True

def Unpaired (rs : List Record) := ∀ r ∈ rs, r.pairedFields.isNone

private theorem record_hit (hit : findRecord p n = .ok r) : findDecl? p.records Record.name n = some r := by
  unfold findRecord at hit
  cases eq : findDecl? p.records Record.name n <;> rw [eq] at hit <;> first | contradiction | cases Except.ok.inj hit; rfl

theorem Unpaired.paired (single : Unpaired c.program.records) (op : Op) : Paired c op := by
  unfold Paired
  split <;> try trivial
  intro n args r _ found pair
  have no := single r (findDecl?_member (record_hit found)).1
  simp [Option.isNone_iff_eq_none.mp no] at pair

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

theorem paired_of_shape (shape : Typing.Shape g op) (records : g.record = findDecl? c.program.records Record.name)
    (slots : ∀ i, g.ty i = (slotAt c.decl i).ty) : Paired c op := by
  unfold Paired
  split <;> try trivial
  intro n args r named found _
  have lookup := record_hit found
  rw [← records] at lookup
  exact Nat.le_of_eq (argumentCount shape ((slots _).trans named) lookup)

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

theorem paired_member (count : Arity p d wrapper fields)
    (hit : pairedMembers p d wrapper left right fields = .ok positions) (h : e ∈ positions) :
    e.1 ∈ fields := by
  unfold pairedMembers at hit
  split at hit <;> try contradiction
  rename_i name args ty
  obtain ⟨r,found,hit⟩ := bind_ok hit
  split at hit <;> try contradiction
  rename_i roles paired
  obtain ⟨⟨i,root⟩,hi,done⟩ := mapM_produced hit h
  obtain ⟨pair,inside⟩ := bound paired hi
  have lt : i < fields.length := Nat.lt_of_lt_of_le inside (count _ _ _ ty found pair)
  have member : fields[i]! ∈ fields := by simp [getElem!_pos fields i lt]
  repeat' first
    | obtain ⟨_,_,done⟩ := bind_ok done
    | simp only at done
    | split at done
    | contradiction
  cases Except.ok.inj done
  exact member

end Vive.Core.Check.Flow
