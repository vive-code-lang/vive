-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Words.Gap

/-! Both gap-only loops use the unprocessed gap count
    as the termination measure. Their common invariant
    identifies all future output as repeated separators. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Words

namespace Gaps
def pc (u : Option UInt64) := if u.isSome then 12 else 17
def good (u : Option UInt64) (r : Request) := ∀ w,u=some w → singleton r w
variable {p : Checked} {q : CheckedProc} (b : Reader p q) {r : Request} {i : Nat} {u : Option UInt64} {ys : List Value}
local notation "m" => mem r
local notation "go" => run p (policy r) q m
include b
private theorem closed :
    Returns p (policy r) 2 ⟨q,pc u,gaps_ r (xs r) 0 u⟩ m true (output r) m := by
  have ok := end_ (r:=r) (ys:=xs r) (u:=u) (show 0<2^64 by decide)
  rw [decide_eq_true rfl] at ok
  have last : Returns p (policy r) 1 ⟨q,33,gaps_ r (xs r) 0 u⟩ m true (output r) m := done b
  cases u
  · exact last.before (step (b.body.site 17) ok)
  · exact last.before (step (b.body.site 12) ok)
private theorem cycle (v : good u r) (sized : i+1<2^64) (space : ys.length+width r≤size_ r) :
    ∃ k,k≤5 ∧ go (n+k) (pc u) (gaps_ r ys (i+1) u)=go n (pc u) (gaps_ r (ys++sep r) i u) := by
  have ok := end_ (r:=r) (ys:=ys) (u:=u) sized
  rw [decide_eq_false (Nat.succ_ne_zero _)] at ok
  cases u with
  | none =>
    have app : runOp (policy r) (gaps_ r ys (i+1) none) m (.appendSlice 2 1)=
        .ok ⟨true,gaps_ r (ys++sep r) (i+1) none,m⟩ := appended space
    refine ⟨4,by decide,?_⟩
    change go (n+4) 17 _=go n 17 _
    exact (step (b.body.site 17) ok).trans ((step (b.body.site 18) app).trans ((step (b.body.site 19) less).trans (jump (b.body.site 20))))
  | some w =>
    refine ⟨5,by decide,?_⟩
    change go (n+5) 12 _=go n 12 _
    rw [step (b.body.site 12) ok,if_neg (by decide),step (b.body.site 13) set,if_pos rfl,
      step (b.body.site 14) (push (v w rfl) space),if_pos rfl,step (b.body.site 15) less,if_pos rfl]
    exact jump (b.body.site 16)
private theorem all (v : good u r) (sized : i<2^64) (same : ys++copies r i=xs r) :
    Returns p (policy r) (2+5*i) ⟨q,pc u,gaps_ r ys i u⟩ m true (output r) m := by
  induction i generalizing ys with
  | zero =>
    have eq : ys=xs r := by simpa [copies] using same
    subst ys;exact closed b
  | succ i ih =>
    rw [one_copy,←List.append_assoc] at same
    have enough : ys.length+width r≤size_ r := by
      have := space r _ _ _ same
      simpa [sep,extent] using this
    have done := ih (by omega) same
    obtain ⟨k,small,trip⟩ := cycle (n:=2+5*i) b v sized enough
    exact (done.before trip).extend (by omega)
private theorem single (v : singleton r w) (h : width r=1) :
    go (n+4) 8 (frame r)=go n 12 (gaps_ r [] (gaps r) (some w)) := by
  rw [step (b.body.site 8) small,decide_eq_true h,if_pos rfl,step (b.body.site 9) (fetch v),if_pos rfl,
    step (b.body.site 10) project,if_pos rfl]
  exact step (b.body.site 11) drop_
theorem run_ (valid : words r) (eq : size_ r=cost r) :
    Returns p (policy r) (6+5*count r) ⟨q,8,frame r⟩ m true (output r) m := by
  have full : []++copies r (gaps r)=xs r := (allGaps r eq).symm
  have len : gaps r≤count r := Nat.sub_le _ _
  by_cases h : width r=1
  · obtain ⟨w,word_⟩ := unique h valid
    have good : good (some w) r := fun _ hv=>Option.some.inj hv ▸ word_
    have end_ := all b good (fitsGap r) full
    exact (end_.before (single b word_ h)).extend (by omega)
  · have good : good none r := fun _ h=>by contradiction
    have end_ := all b good (fitsGap r) full
    have ok := small (r:=r)
    rw [decide_eq_false h] at ok
    have trip := step (p:=p) (n:=2+5*gaps r) (b.body.site 8) ok
    exact (end_.before trip).extend (by omega)
end Gaps
end Words
end Joining

end Vive.Core.Reference.Library.Collection
