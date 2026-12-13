-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Copy.Gaps

/-! Compose both selected workers without treating allocation
    denial or an overflowing sum as a partial join. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy

def spec (r : Request) := r.spec true
variable {p : Checked} {q : CheckedProc} (b : Reader p q) {r : Request}
local notation "before" => r.rows.mem

include b
private theorem publish (fit : fits r) :
    Returns p (policy r) (10+11*count r) ⟨q,2,sized r⟩ before (r.ok true) (out r) (mem r) := by
  by_cases h : onlyGaps r
  · obtain ⟨n,short,go⟩ := dispatch (fuel:=15+6*gaps r) b fit
    rw [if_pos h] at go
    exact ((separators b h).before go).extend (by have := h.1;unfold gaps;omega)
  · obtain ⟨n,short,go⟩ := dispatch (fuel:=5+11*count r) b fit
    rw [if_neg h] at go
    exact ((allocate b fit).before go).extend (by omega)

def build : Adapter.Implementation spec p q where
  cost := ⟨b.measure.cert.cost.fixed+12,b.measure.cert.cost.rate+11⟩
  executes r := by
    let a := r.measures true
    let start := initial r (val (width r))
    let f := initial r (val (width r)) a.out
    have w : a.gap = (width r).toUInt64 := by simp [a,Request.measures,Request.gap,extent]
    have len : runOp (policy r) (initial r) r.rows.mem (.len 3 1) = .ok ⟨true,start,r.rows.mem⟩ := rfl
    have pass : ([0,3,4].map fun i=>start[i]!).toArray = a.spec.args := by
      simp only [Measure.spec,Measure.args,w]
      rfl
    have restored : restoreArgs (moveArgs start [0,3,4]) [0,3,4] a.spec.out = f := by
      simp only [Measure.spec,Measure.args,w]
      rfl
    have rest : Returns p (policy r) (10+11*count r) ⟨q,if a.okay then 2 else 13,f⟩
        r.rows.mem (r.ok true) (out r) (mem r) := by
      have n : a.total = size_ r := r.measured true
      have ok_ : a.okay = decide (fits r) := by unfold Measure.okay;rw [n]
      by_cases h : fits r
      · have yes := ok_.trans (decide_eq_true h)
        have eq : f = sized r := by simp [f,Measure.out,yes,n,sized]
        rw [if_pos yes,eq]
        exact publish b h
      · have no := ok_.trans (decide_eq_false h)
        have eq : r.result true = (false,r.rows.mem) := if_neg h
        simp only [no,mem,out,Request.spec,Request.call,Request.ok,Request.after,eq,Bool.false_eq_true,↓reduceIte]
        have refused : Returns p (policy r) 1 ⟨q,13,f⟩ r.rows.mem false (r.args true none) r.rows.mem :=
          ⟨_,ret (b.body.site 13),rfl⟩
        exact refused.extend (by omega)
    have invoke_ := b.measure.call (b.body.site 1) pass (b.measure.cert.executes a) (Nat.le_refl 3) restored rest
    have begins : Machine.frame q (r.args true none) = ⟨q,0,initial r⟩ := by
      rw [Machine.frame,entry_vacant_locals b.body.vacant]
      rfl
    have bound : b.measure.cert.cost.bound (count r)+1+(10+11*count r)+1 ≤
        b.measure.cert.cost.fixed+12+(b.measure.cert.cost.rate+11)*count r := by
      unfold Adapter.Cost.bound;rw [Nat.add_mul];omega
    change Returns p (policy r) _ (Machine.frame q (r.args true none)) r.rows.mem (r.ok true) (out r) (mem r)
    rw [begins]
    exact (invoke_.before (step (b.body.site 0) len)).extend bound
omit b

def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) := do
  let measure ← Library.Worker.find? p q 1 (Measure.read? p)
  let copy_ ← Library.Worker.find? p q 7 (fun q=>body? q Cloning.Repeat.code 7)
  let body ← body? q (code measure.name copy_.name) 10
  return build ⟨measure,copy_,body.down⟩

end Vive.Core.Reference.Library.Collection.Joining.Copy
