-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Push.Return

/-! The selected row push checks the row counter before mutation,
    prepares capacity, then delegates to the dense transfer kernel. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Push
variable (g : Kernel p q) (r : Request)
private def cap := Scratch.mk (word r.table.cells.cap.toUInt64) none
private def all_ := {cap r with length:=word r.row.len.toUInt64}
private theorem prepare (zero : r.table.cells.cap=0) :
    runOp r.policy (open_ r (all_ r)) r.mem (.reserve 3 (.reg 7)) =
      .ok ⟨r.initial.ok,acquired r (all_ r),r.initial.mem⟩ := by
  let f := open_ r (all_ r)
  have old : liveAt f 3=.ok (.buffer r.table.cells.cap r.table.cells.items) := rfl
  have n : readArg f (.reg 7)=.ok r.row.len.toUInt64 := rfl
  have initial : r.initial = ⟨r.permit.1,if r.permit.1 then r.row.len else 0,r.permit.2⟩ := by
    simp only [Request.initial,zero,↓reduceIte]
  change runOp r.policy f r.mem _=_
  simp only [runOp,old,n,Value.growth,UInt64.toNat_ofNat_of_lt' (Dense.sized r.allocated),zero,Nat.sub_zero,
    bind,Except.bind,pure,Except.pure]
  by_cases empty : r.row.len=0
  · have same : r.initial=⟨true,r.table.cells.cap,r.mem⟩ := by
      simp [initial,Request.permit,Reference.request,empty,zero]
    simp only [empty,Nat.le_refl,↓reduceIte,acquired,Request.dst,same]; rfl
  rw [if_neg (show ¬r.row.len ≤ 0 by omega)]
  have permit : Reference.request r.policy r.mem r.row.len=r.permit := rfl
  rw [permit]
  cases allowed : r.permit with
  | mk ok after =>
    cases ok
    · have h : r.initial.ok=false := by rw [initial,allowed]
      rw [acquired,r.unchanged (.inr h),initial,allowed]; rfl
    · simp only [acquired,Request.dst,initial,allowed,↓reduceIte]; rfl

include g in
private theorem attempted (enough : r.space) (t : Scratch) :
    Returns p r.policy (g.budget r+5) ⟨q,if r.initial.ok then 7 else 12,acquired r t⟩ r.initial.mem r.ok r.out r.after := by
  cases allowed : r.initial.ok
  · simp only [Request.out,Request.ok,Request.after,enough,allowed,decide_true,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,↓reduceIte,acquired,r.unchanged (.inr allowed)]
    exact refuse_ (n:=g.budget r+2) g r t
  · exact runJoin g r t enough allowed
include g in
private theorem reserved (enough : r.space) :
    Returns p r.policy (g.budget r+7) ⟨q,if r.table.cells.cap=0 then 5 else 7,open_ r (cap r)⟩
      r.mem r.ok r.out r.after := by
  by_cases z : r.table.cells.cap=0
  · rw [if_pos z]
    have size : runOp r.policy (open_ r (cap r)) r.mem (.len 7 2)=.ok ⟨true,open_ r (all_ r),r.mem⟩ := rfl
    exact (attempted g r enough _).before ((step (g.body.site 5) size).trans (step (g.body.site 6) (prepare r z)))
  rw [if_neg z]
  have pay : r.initial.ok := by simp [Request.initial,z]
  have original : r.initial.mem=r.mem := by simp [Request.initial,z]
  have run_ := runJoin g r (cap r) enough pay
  rw [acquired,r.unchanged (.inl z),original] at run_
  exact run_.extend (by omega)

private theorem first :
    runOp r.policy (open_ r (cap r)) r.mem (.cmp .eq (.reg 6) (.lit 0)) =
      .ok ⟨decide (r.table.cells.cap=0),open_ r (cap r),r.mem⟩ := by
  have bound : r.table.cells.cap < UInt64.size := Nat.lt_of_le_of_lt r.valid.allocation.2 (by decide)
  have test : (r.table.cells.cap.toUInt64 == 0)=decide (r.table.cells.cap=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' bound,UInt64.toNat_zero,decide_eq_true_eq]
  rw [←test]; rfl
include g in
private theorem staged (enough : r.space) :
    Returns p r.policy (g.budget r+10) ⟨q,2,pending r {}⟩ r.mem r.ok r.out r.after := by
  have unpack : runOp r.policy (pending r {}) r.mem (.unpack 1 [2])=.ok ⟨true,open_ r {},r.mem⟩ := rfl
  have size : runOp r.policy (open_ r {}) r.mem (.capacity 6 3)=.ok ⟨true,open_ r (cap r),r.mem⟩ := rfl
  have calls : run p r.policy q r.mem (g.budget r+10) 2 (pending r {}) =
      run p r.policy q r.mem (g.budget r+7) (if decide (r.table.cells.cap=0) then 5 else 7) (open_ r (cap r)) :=
    (step (g.body.site 2) unpack).trans ((step (g.body.site 3) size).trans (step (g.body.site 4) (first r)))
  simp only [decide_eq_true_eq] at calls
  exact (reserved g r enough).before calls
include g in
private theorem step_ :
    Returns p r.policy (g.budget r+10) ⟨q,if decide r.space then 2 else 13,pending r {}⟩ r.mem r.ok r.out r.after := by
  by_cases h : r.space
  · rw [decide_eq_true h]; exact staged g r h
  simp only [Request.after,Request.out,Request.ok,h,decide_false,Bool.false_eq_true,Bool.false_and,↓reduceIte]
  exact retained (n:=g.budget r+8) g r {}
def Kernel.cost (g : Kernel p q) : Adapter.Cost := ⟨g.child.cert.cost.fixed+12,g.child.cert.cost.rate⟩
theorem Kernel.runs (g : Kernel p q) (r : Request) : (spec r).runs p q (g.cost.bound r.row.len) := by
  change Returns _ _ _ (Machine.frame q r.args) r.mem r.ok r.out r.after
  rw [Machine.frame,entry_vacant_locals g.body.vacant]
  have cost_ : g.cost.bound r.row.len=g.budget r+12 := by simp [Kernel.cost,Kernel.budget,Adapter.Cost.bound]; omega
  rw [cost_]
  have a : runOp r.policy (restored r {}) r.mem (.unpack 0 [3,4,5])=.ok ⟨true,pending r {},r.mem⟩ := rfl
  have b : runOp r.policy (pending r {}) r.mem (.cmp .lt (.reg 5) (.lit 18446744073709551615)) =
      .ok ⟨decide r.space,pending r {},r.mem⟩ := rfl
  exact (step_ g r).before ((step (g.body.site 0) a).trans (step (g.body.site 1) b))
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation spec p q) :=
  (inspect? p q).map fun g => ⟨g.cost,g.runs⟩
end Push
end Fixed

end Vive.Core.Reference.Library.Collection
