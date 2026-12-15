-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Insert.Growth
import Vive.Core.Reference.Library.Collection.Delegate
import Vive.Core.Reference.Library.Collection.Laws.Construction.Model

/-! Follow the capacity request through the selected growth worker.
    Spare capacity and unrepresentable growth skip the allocator. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open WordVector.Capacity

def owner (r : Request) (cap : Nat) := #[some (Value.buffer cap r.items)]
private def input (r : Request) : Input :=
  ({policy:=r.policy,mem:=r.mem} : Input).bind Sequence.buffer (r.cap,r.items)

private def before := [some (store Sequence.buffer)]
private def cap := capacity Sequence.buffer
private def allocate (n : Scalar) : Tree Outcome :=
  let d := Demand.grow Sequence.buffer n
  .branch (.admit [] d) (success [some (Issue.mark [] d)] [.request d true])
    (.leaf ⟨false,before,[.request d false]⟩)
private def plan : Contract :=
  ⟨before,.branch (.cmp .lt (length Sequence.buffer) cap) (success before)
    (.branch (.cmp .eq cap 0) (allocate 4)
      (.branch (.cmp .le cap (cap+cap)) (allocate (cap+cap)) (refuse before)))⟩

def roomSpec (r : Request) : Adapter.Call :=
  ⟨owner r r.cap,r.mem,r.policy,0,(room r).ok,owner r (room r).cap,(room r).mem⟩

private theorem requested (r : Request) (full : ¬r.items.size < r.cap) (fit : fits r.cap)
    (width : index (input r) n = growth r.cap) :
    (Contract.mk before (allocate n)).spec (input r)=roomSpec r := by
  let d := Demand.grow Sequence.buffer n
  have ask : d.ask (input r) r.mem = ticket r := by
    change Reference.request r.policy r.mem (index (input r) n-r.cap) = _
    rw [width];rfl
  have store : d.build (input r) r.mem.owners = .buffer (growth r.cap) r.items := by
    change (if index (input r) n≤r.cap then _ else Value.buffer (index (input r) n) r.items)=_
    rw [width,if_neg (Nat.not_le_of_lt (larger _))]
  unfold allocate
  rw [Construction.conditional]
  simp only [roomSpec,room,if_neg full,if_pos fit]
  change (if (d.ask (input r) r.mem).1 then _ else _) = _
  rw [ask]
  cases res : ticket r with
  | mk ok mem =>
    have paid : d.paid (input r) r.mem ok = mem := by simp [Demand.paid,ask,res,d,Demand.creates,Demand.relinquish]
    cases ok
    · change Adapter.Call.mk _ _ _ _ _ _ (d.paid (input r) r.mem false) = _
      rw [paid];rfl
    · change Adapter.Call.mk _ _ _ _ _ #[some (d.build (input r) r.mem.owners)] (d.paid (input r) r.mem true) = _
      rw [paid,store];rfl

private theorem meaning (r : Request) : plan.spec (input r) = roomSpec r := by
  unfold plan
  rw [Construction.conditional]
  change (if IR.Cmp.lt.eval r.items.size.toUInt64 r.cap.toUInt64 then _ else _) = _
  rw [cmp_lt (Nat.lt_of_le_of_lt r.valid r.fit) r.fit]
  simp only [decide_eq_true_eq]
  split
  · simp only [roomSpec,room,if_pos ‹_›];rfl
  · rename_i full
    rw [Construction.conditional]
    change (if IR.Cmp.eq.eval r.cap.toUInt64 0 then _ else _) = _
    simp only [IR.Cmp.eval,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' r.fit,UInt64.toNat_zero]
    split
    · rename_i z
      exact requested r full (by rw [z];decide) (by rw [z];rfl)
    · rename_i nz
      rw [Construction.conditional]
      have double : evaluate (input r) (cap+cap) = (growth r.cap).toUInt64 := by
        rw [growth,if_neg nz];exact (UInt64.ofNat_add ..).symm
      have carry : IR.Cmp.le.eval r.cap.toUInt64 (growth r.cap).toUInt64 = fits r.cap := by
        unfold fits growth;rw [if_neg nz];exact addition_fits r.fit r.fit
      change (if IR.Cmp.le.eval r.cap.toUInt64 (evaluate (input r) (cap+cap)) then _ else _) = _
      rw [double,carry]
      split
      · rename_i fit
        exact requested r full fit (by unfold index;rw [double,UInt64.toNat_ofNat_of_lt' (of_decide_eq_true fit)])
      · simp only [roomSpec,room,if_neg full,if_neg ‹_›];rfl

def room? := Delegate.lift roomSpec input meaning
end Vive.Core.Reference.Library.Collection.Dense.Insert
