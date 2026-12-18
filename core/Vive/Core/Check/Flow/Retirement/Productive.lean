-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Retirement.Updates
import Vive.Core.Check.Flow.Inspection
import Vive.Core.Result.Lists

/-! At a successful release, every rebased descriptor has a surviving
    lender. If the parent search cannot justify the transfer, the issuer keeps the old
    descriptor, whose outstanding loan then prevents the release. -/
namespace Vive.Core.Check.Flow.Retirement
variable {c : Config} {pc i j : Nat} {op : Op} {row : Payload}

def Observed (c : Config) (pc : Nat) (op : Op) (y n : Nat) (row : Payload) :=
  let s := Flow.promote c (.step op y n) row
  ∃ out, outcomes c pc s.live s.loans op = .ok out

theorem observed (h : Confirmed c pc row) (read : c.code[pc]? = some (.step op y n)) : Observed c pc op y n row := by
  obtain ⟨_,_,sent⟩ := h
  simp only [getElem!_def,read] at sent
  cases sent
  exact ⟨_,by assumption⟩

theorem anchors (ok : Observed c pc op y n row) :
    WindowOrigins.retained? (fun i => (c.scope.slot i).name) (fun i => (c.scope.slot i).origins)
      (Flow.promote c (.step op y n) row).live (Typing.endingSlots op) c.returnedWindows = none := by
  obtain ⟨_,ran⟩ := ok
  obtain ⟨_,pass,_⟩ := Result.bind_ok ran
  obtain ⟨_,guard,_⟩ := Result.bind_ok pass
  unfold checkAnchors at guard
  rw [← c.lenders.property]
  by_cases empty : c.lenders.val.isEmpty
  · simp [WindowOrigins.retained?,Std.HashSet.contains_of_isEmpty empty,Id.run]
  simp only [empty,Bool.false_eq_true,↓reduceIte,pure_bind] at guard
  split at guard
  · have := located guard
    contradiction
  exact Option.eq_none_iff_forall_not_mem.mpr (by assumption)

private theorem nonscalar (h : t.isLoan) : !Ty.isScalar t := by
  cases t <;> first | rfl | contradiction

private theorem window (cfg : Configured c) (mem : i ∈ c.returnedWindows) : c.loanStates := by
  obtain ⟨_,d,_,_,_,rfl⟩ := cfg
  change i ∈ namedWindows d.slots.toArray at mem
  rw [namedWindows_eq] at mem
  obtain ⟨bounded,selected⟩ := List.mem_filter.mp mem
  have inside := List.mem_range.mp bounded
  rw [getElem!_pos _ i inside] at selected
  exact Array.any_eq_true.mpr ⟨i,inside,nonscalar (rebases_loan selected)⟩

private theorem locked {s : Live} (parent : j ∈ s[i]!.parents) : SlotState.hasLoan s j := by
  by_cases hi : i < s.size
  · rw [getElem!_pos s i hi] at parent
    exact Array.any_eq_true.mpr ⟨i,hi,(PlaceLoans.retained _).mpr parent⟩
  rw [getElem!_neg s i hi] at parent
  contradiction

private def clear (s : Live) (ids : List Nat) := ids.foldl (fun v i => mark v i false) s

private theorem clear_other (s : Live) (out : i ∉ ids) : (clear s ids)[i]! = s[i]! := by
  induction ids generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at out
    change (clear (mark s x false) xs)[i]! = _
    rw [ih _ out.2,mark,set_cell,if_neg (fun h => out.1 h.1.symm)]

private theorem ending (hit : transfer scope pc held_ s (.endLoans ids) = .ok out) :
    ∀ j ∈ ids, j ≥ scope.decl.args.length ∧ SlotState.hasLoan (clear s ids) j = false := by
  obtain ⟨_,act,_⟩ := Result.bind_ok hit
  obtain ⟨_,scan,_⟩ := Result.bind_ok act
  refine Result.each scan ?_
  intro j prev ack ran
  dsimp only at ran
  split at ran <;> try contradiction
  rename_i cond
  split at ran <;> try contradiction
  rename_i unlocked
  cases ran
  exact ⟨⟨_,rfl⟩,of_decide_eq_true (Bool.and_eq_true_iff.mp cond).1,Bool.eq_false_iff.mpr unlocked⟩

private theorem dropping (hit : transfer scope pc held_ s (.drop j) = .ok out) : held_ j = false := by
  obtain ⟨_,act,_⟩ := Result.bind_ok hit
  obtain ⟨_,need,_⟩ := Result.bind_ok act
  obtain ⟨_,_,free⟩ := Result.bind_ok need
  unfold requireAvailable at free
  split at free <;> try contradiction
  exact Bool.eq_false_iff.mpr (by assumption)

private theorem releasing (done : transfer scope pc (SlotState.hasLoan s) s op = .ok out)
    (outside : i ∉ Typing.endingSlots op) (parent : j ∈ s[i]!.parents) : j ∉ Typing.endingSlots op := by
  intro ends
  unfold Typing.endingSlots at ends
  split at ends <;> try contradiction
  · have checked := ending done
    rw [←clear_other s outside] at parent
    exact Bool.noConfusion ((locked parent).symm.trans (checked j ends).2)
  cases List.mem_singleton.mp ends
  exact Bool.noConfusion ((locked parent).symm.trans (dropping done))

theorem productive (cfg : Configured c) (ok : Observed c pc op y n row) :
    Productive c.slots (Typing.scheduled op) row.live (Typing.endingSlots op) c.returnedWindows := by
  intro i mem on absent
  have enabled := window cfg mem
  obtain ⟨s,hit,eq⟩ := orphan mem on absent
  obtain ⟨⟨a,b⟩,sent⟩ := ok
  simp only [Flow.promote,hit] at sent
  obtain ⟨_,done,_⟩ := transferred sent
  have scan : (PlaceLoans.ofState c.places c.slots s.val).roots.contains = SlotState.hasLoan s.val :=
    funext fun _ => (PlaceLoans.ofState_indexed _ _ _).scan
  simp only [enabled,if_true,scan] at done
  obtain ⟨_,uses,kept⟩ := WindowOrigins.active_iff.mp on
  obtain ⟨j,parent,stop⟩ := List.any_eq_true.mp uses
  rw [WindowOrigins.parents,cell,←eq] at parent
  exact releasing done kept parent (List.contains_iff_mem.mp stop)

end Vive.Core.Check.Flow.Retirement
