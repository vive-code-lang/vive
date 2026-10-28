import ExchangeMachine

namespace TypedSplit.SiblingOrder
open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine MachineWorker

structure Exchange where
  first : UInt64
  count : UInt64
  index : UInt64
  item : Value

private def Exchange.position (q : Exchange) := q.first.toNat + q.index.toNat

/-- The caller observes the entire backing, its displaced item, the ordinary
    success or refusal and the original allocator state. -/
def Observed (p : Checked) (policy : RunPolicy) (worker : CheckedProc) (cap fuel : Nat)
    (mem : Memory) (q : Exchange) (cells changed : Array Value) (displaced : Value) : Prop :=
  ∃ scratch, exec p policy (fuel+4) (frame worker (arguments cap cells q.first q.count q.index q.item)) [] mem =
    .ok (.returned (decide (q.index < q.count)) (registers cap changed q.first q.count q.index displaced scratch), mem)

def BothOrders (p : Checked) (policy : RunPolicy) (worker : CheckedProc) (cap fuel : Nat)
    (mem : Memory) (cells : Array Value) (left right : Exchange) : Prop :=
  ∃ afterLeft afterRight final leftOut rightOut,
    Observed p policy worker cap fuel mem left cells afterLeft leftOut ∧
    Observed p policy worker cap fuel mem right afterLeft final rightOut ∧
    Observed p policy worker cap fuel mem right cells afterRight rightOut ∧
    Observed p policy worker cap fuel mem left afterRight final leftOut

private def effect (q : Exchange) (cells : Array Value) : Array Value × Value :=
  if q.index < q.count then (IndexedBuffer.exchange cells q.position q.item).getD (cells, q.item)
  else (cells, q.item)

private theorem effect_size (q : Exchange) (cells : Array Value) :
    (effect q cells).1.size = cells.size := by
  by_cases localIndex : q.index < q.count
  · by_cases inside : q.position < cells.size <;> simp [effect, IndexedBuffer.exchange, localIndex, inside]
  · simp [effect, localIndex]

private theorem observed_effect (p : Checked) (policy : RunPolicy) (worker : CheckedProc)
    (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (cap fuel : Nat) (mem : Memory) (q : Exchange) (cells : Array Value) (size : UInt64)
    (extent : size.toNat = cells.size) (fits : q.first.toNat + q.count.toNat ≤ size.toNat) :
    Observed p policy worker cap fuel mem q cells (effect q cells).1 (effect q cells).2 := by
  by_cases localIndex : q.index < q.count
  · have room := UInt64.lt_iff_toNat_lt.mp localIndex
    have inside : q.first.toNat + q.index.toNat < cells.size := by omega
    refine ⟨some (.word (q.first+q.index)), ?_⟩
    simpa [effect, IndexedBuffer.exchange, localIndex, inside, Exchange.position, afterReturn] using
      accepted p policy worker body oneLocal [] mem cap cells q.first q.count q.index size q.item extent fits localIndex fuel
  · refine ⟨none, ?_⟩
    simpa [effect, localIndex, afterReturn] using
      refused p policy worker body oneLocal [] mem cap cells q.first q.count q.index q.item localIndex (fuel+2)

/-- Two ordered disjoint child ranges may be run in either order. Both actual
    executions have the same final cells and give each caller its own result.
    Either child may refuse, including after a successful sibling exchange. -/
theorem commute (p : Checked) (policy : RunPolicy) (worker : CheckedProc)
    (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (cap fuel : Nat) (mem : Memory) (cells : Array Value) (size : UInt64)
    (left right : Exchange) (extent : size.toNat = cells.size)
    (separate : left.first.toNat + left.count.toNat ≤ right.first.toNat)
    (fits : right.first.toNat + right.count.toNat ≤ size.toNat) :
    BothOrders p policy worker cap fuel mem cells left right := by
  let l := effect left cells
  let r := effect right cells
  have leftFits : left.first.toNat + left.count.toNat ≤ size.toNat := by omega
  have lSize : size.toNat = l.1.size := extent.trans (effect_size left cells).symm
  have rSize : size.toNat = r.1.size := extent.trans (effect_size right cells).symm
  have same : (effect right l.1).1 = (effect left r.1).1 ∧
      (effect right l.1).2 = r.2 ∧ (effect left r.1).2 = l.2 := by
    by_cases li : left.index < left.count <;> by_cases ri : right.index < right.count
    · have lroom := UInt64.lt_iff_toNat_lt.mp li
      have rroom := UInt64.lt_iff_toNat_lt.mp ri
      have lb : left.position < cells.size := by unfold Exchange.position; omega
      have rb : right.position < cells.size := by unfold Exchange.position; omega
      have different : left.position ≠ right.position := by unfold Exchange.position; omega
      simp [l, r, effect, li, ri, IndexedBuffer.exchange, lb, rb, different, Ne.symm different,
        Array.set_comm left.item right.item different]
    · simp [l, r, effect, li, ri]
    · simp [l, r, effect, li, ri]
    · simp [l, r, effect, li, ri]
  refine ⟨l.1, r.1, (effect right l.1).1, l.2, r.2,
    observed_effect p policy worker body oneLocal cap fuel mem left cells size extent leftFits, ?_,
    observed_effect p policy worker body oneLocal cap fuel mem right cells size extent fits, ?_⟩
  · rw [← same.2.1]
    exact observed_effect p policy worker body oneLocal cap fuel mem right l.1 size lSize fits
  · rw [same.1, ← same.2.2]
    exact observed_effect p policy worker body oneLocal cap fuel mem left r.1 size rSize leftFits

/-- A valid split supplies the disjoint ranges, including either empty child. -/
theorem split_commute (p : Checked) (policy : RunPolicy) (worker : CheckedProc)
    (body : Body worker.code.toList) (oneLocal : worker.decl.locals.length = 1)
    (cap fuel : Nat) (mem : Memory) (cells : Array Value) (size cut li ri : UInt64)
    (leftItem rightItem : Value) (extent : size.toNat = cells.size) (valid : cut ≤ size) :
    BothOrders p policy worker cap fuel mem cells ⟨0,cut,li,leftItem⟩ ⟨cut,size-cut,ri,rightItem⟩ := by
  apply commute p policy worker body oneLocal cap fuel mem cells size _ _ extent
  · simp
  · change cut.toNat + (size-cut).toNat ≤ size.toNat
    rw [UInt64.toNat_sub_of_le size cut valid]
    have := UInt64.le_iff_toNat_le.mp valid
    omega

end TypedSplit.SiblingOrder
