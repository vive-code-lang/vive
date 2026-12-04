-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Words.Gaps
import Vive.Core.Reference.Library.Collection.Joining.Words.Rows

/-! The selected word join chooses between row copying,
    repeated separator appends and repeated scalar puts.
    Its exact result is independent of the chosen path. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Words

variable {p : Checked} {q : CheckedProc} (b : Reader p q) {r : Request}
local notation "m" => mem r
local notation "op" => runOp (policy r)
local notation "go" => run p (policy r) q m
def start (r : Request) := slots r [] none none none
def count_ (r : Request) := slots r [] (val (count r)) none none
def gaps_ (r : Request) := slots r [] (val (count r)) (val (gaps r)) none
private theorem init : Opening.Mode.words.started r=start r := by
  have len : (r.measures true).gap=(width r).toUInt64 := by simp [Request.measures,Request.gap,extent]
  simp only [Opening.Mode.started,Opening.Mode.work,Opening.Mode.origin,Opening.Mode.paired,len];rfl
private theorem zero (h : fits r) :
    op (start r) m (.cmp .eq (.reg 3) (.lit 0))=.ok ⟨decide (size_ r=0),start r,m⟩ := by
  rw [←equal h (by decide : 0<2^64)];rfl
private theorem measure : op (start r) m (.len 9 0)=.ok ⟨true,count_ r,m⟩ := by
  unfold count_ count Rows.len;rw [r.rows.count];rfl
private theorem sub (h : size_ r≠0) : op (count_ r) m (.bin .sub 10 (.reg 9) (.lit 1))=.ok ⟨true,gaps_ r,m⟩ := by
  have neq := nonempty h
  have eq : (count r).toUInt64-1=(gaps r).toUInt64 := word_sub (a:=count r) (b:=1) (by omega)
  unfold gaps_ val;rw [←eq];rfl
private theorem mul : op (gaps_ r) m (.bin .mul 11 (.reg 10) (.reg 8))=.ok ⟨true,frame r,m⟩ := by
  have eq : (cost r).toUInt64=(gaps r).toUInt64*(width r).toUInt64 := by simp [cost]
  unfold frame work val;rw [eq];rfl
private theorem test (ok : fits r) : op (frame r) m (.cmp .eq (.reg 3) (.reg 11))=.ok ⟨decide (size_ r=cost r),frame r,m⟩ := by
  rw [←equal ok (fitsCost ok)];rfl
include b
private theorem before (ok : fits r) (nz : size_ r≠0) :
    go (n+5) 3 (start r)=go n (if size_ r=cost r then 8 else 21) (frame r) := by
  rw [step (b.body.site 3) (zero ok),decide_eq_false nz,if_neg (by decide),step (b.body.site 4) measure,if_pos rfl,
    step (b.body.site 5) (sub nz),if_pos rfl,step (b.body.site 6) mul,if_pos rfl,step (b.body.site 7) (test ok)]
  simp only [decide_eq_true_eq]
private theorem joined (ok : fits r) (v : words r) :
    Opening.continuation .words r (r.vector true (xs r)) (10+11*count r+1) p q := by
  unfold Opening.continuation
  rw [init]
  by_cases e : size_ r=0
  · have empty : xs r=[] := List.length_eq_zero_iff.mp e
    have close : Returns p (policy r) 1 ⟨q,33,start r⟩ m true (output r) m := by
      unfold start;rw [←empty]; exact done b
    have end_ := zero ok
    rw [decide_eq_true e] at end_
    exact (close.before (step (b.body.site 3) end_)).extend (by omega)
  · by_cases gaps : size_ r=cost r
    · have trip := before (n:=6+5*count r) b ok e
      rw [if_pos gaps] at trip
      exact ((Gaps.run_ b v gaps).before trip).extend (by omega)
    · have trip := before (n:=3+11*count r) b ok e
      rw [if_neg gaps] at trip
      exact ((RowsPath.run_ b).before trip).extend (by omega)
def build : Adapter.Implementation spec p q where
  cost := ⟨b.w.cert.cost.fixed+14,b.w.cert.cost.rate+11⟩
  executes x := by
    let r := x.val
    have go_ := Opening.executed (r:=r) b (fun ok=>joined b (r.fits true ok) x.property)
    have enough : b.w.cert.cost.bound (count r)+1+(10+11*count r+2)+1≤
        (b.w.cert.cost.fixed+14)+(b.w.cert.cost.rate+11)*count r := by unfold Adapter.Cost.bound;rw [Nat.add_mul];omega
    exact go_.extend enough
omit b
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (Opening.read? p q .words).map build
end Words
end Joining

end Vive.Core.Reference.Library.Collection
