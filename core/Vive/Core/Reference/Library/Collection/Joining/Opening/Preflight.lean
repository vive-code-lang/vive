-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Opening.Code

/-! The public caller receives its exact requested length
    from the private worker. The only allocation follows a
    representable length, and refusals preserve both roots. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Opening

variable {p : Checked} {q : CheckedProc} {k : Mode} (s : Reader p q k) {r : Request}
local notation "pol" => r.rows.policy
local notation "mem" => r.rows.mem
local notation "final_" => r.after k.paired
local notation "op" => runOp pol
private theorem frame (b : Reader p q k) : Machine.frame q (k.input r)=⟨q,0,k.init r⟩ := by
  rw [Machine.frame,entry_vacant_locals b.body.vacant];cases k <;> rfl
private theorem start : op (k.init r) mem k.setup=.ok ⟨true,k.start r,mem⟩ := by
  have eq : (r.measures true).gap=r.sep.size.toUInt64 := by simp [Request.measures,Request.gap,extent]
  cases k
  · rfl
  all_goals simp only [Mode.start,Mode.work,Mode.origin,Mode.paired,eq]; rfl
private theorem ok : (k.origin r).okay=decide (k.valid r) := by
  unfold Measure.okay Mode.origin Mode.valid;rw [r.measured]
private theorem set (h : k.valid r) : k.ready r=k.granted r := by
  have value : (k.origin r).out=val (r.total k.paired) := by
    rw [Measure.out,ok,decide_eq_true h,if_pos rfl,Mode.origin,Request.measured]
  rw [Mode.ready,value];rfl
private theorem alloc (h : k.valid r) : op (k.ready r) mem (.init k.dest (.reg k.size))=
    .ok ⟨k.ok r,if k.ok r then k.started r else k.ready r,final_⟩ := by
  rw [set h]
  have cap : readArg (k.granted r) (.reg k.size)=.ok (r.total k.paired).toUInt64 := by cases k <;> rfl
  have n : (r.total k.paired).toUInt64.toNat=r.total k.paired := UInt64.toNat_ofNat_of_lt' h
  have req : Reference.request pol mem (r.total k.paired)=(k.ok r,final_) := (if_pos h : r.result k.paired=_).symm
  simp only [runOp,cap,n,req,bind,Except.bind,pure,Except.pure]
  cases k.ok r <;> cases k <;> rfl
private theorem restore : restoreArgs (moveArgs (k.start r) k.call) k.call (k.origin r).spec.out=k.ready r := by
  change restoreArgs (moveArgs (k.start r) k.call) k.call #[_ ,_,_] = k.ready r
  cases k <;> simp [Mode.start,Mode.work,Mode.call,Mode.gap,Mode.size,Mode.slots,Mode.ready,restoreArgs,moveArgs,Array.set!,Array.setIfInBounds] <;> rfl
def continuation (k : Mode) (r : Request) (v : Value) (n : Nat) (p : Checked) (q : CheckedProc) :=
  Returns p r.rows.policy n ⟨q,3,k.started r⟩ (r.after k.paired) true (r.args k.paired v) (r.after k.paired)
include s
private theorem no :
    Returns p pol 1 ⟨q,k.no,k.ready r⟩ final_ false (k.input r) final_ := by
  cases k
  · exact ⟨_,ret (s.body.site 7),rfl⟩
  · exact ⟨_,ret (s.body.site 11),rfl⟩
  · exact ⟨_,ret (s.body.site 37),rfl⟩
private theorem resume (rest : k.ok r → continuation k r v (n+1) p q) :
    Returns p pol (n+2) ⟨q,if (k.origin r).okay then 2 else k.no,k.ready r⟩ mem (k.ok r) (k.output r v) final_ := by
  rw [ok,Mode.output]
  by_cases h : k.valid r
  · rw [decide_eq_true h,if_pos rfl]
    have a := alloc h
    cases e : k.ok r
    · simp only [e,Bool.false_eq_true,↓reduceIte] at a
      exact ((no s).before (step (s.body.site 2) a)).extend (by omega)
    · simp only [e,↓reduceIte] at a
      have next : Returns p pol (n+1) ⟨q,3,k.started r⟩ final_ true (r.args k.paired v) final_ := rest e
      exact next.before (step (s.body.site 2) a)
  · have e : r.result k.paired=(false,mem) := if_neg h
    have denied : k.ok r=false := congrArg Prod.fst e
    have m : final_=mem := congrArg Prod.snd e
    rw [decide_eq_false h,denied,←m]
    exact (no s).extend (by omega)
theorem executed (rest : k.ok r → continuation k r v (n+1) p q) :
    Returns p pol (s.w.cert.cost.bound r.rows.len+1+(n+2)+1) (Machine.frame q (k.input r)) mem
      (k.ok r) (k.output r v) final_ := by
  have pass : (k.call.map fun i => (k.start r)[i]!).toArray=(k.origin r).spec.args := by cases k <;> rfl
  have count : k.call.length≤(k.origin r).spec.out.size := Nat.le_refl 3
  have call_ := s.w.call (s.body.site 1) pass (s.w.cert.executes (k.origin r)) count restore (resume s rest)
  rw [frame s]
  exact call_.before (step (s.body.site 0) start)
end Opening
end Joining

end Vive.Core.Reference.Library.Collection
