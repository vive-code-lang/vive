-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Code
import Vive.Core.Reference.Library.Call

/-! The inner invariant tracks a prefix of the current row after
    complete earlier rows. The outer invariant tracks the number
    of complete copies. Each comparison consumes a bounded index. -/
namespace Vive.Core.Reference.Library.Collection

namespace Cloning
namespace Repeat

open Request
variable {r : Request} {n i : Nat} {p : Checked} {q : CheckedProc} (s : Shape q)
local notation "go" => run p r.policy q r.after
local notation "hdr" => r.inner n i
include s
private theorem one (round : n<r.times) (live : i<r.width) :
    go (k+6) 8 (hdr)=go k (if r.width≤i+1 then 14 else 8) (r.inner n (i+1)) := by
  rw [step (s.site 8) (take live),if_pos rfl,
    step (s.site 9) (copy live),if_pos rfl,
    step (s.site 10) (release_ _),if_pos rfl,
    step (s.site 11) (append_ round live),if_pos rfl,
    step (s.site 12) advance,if_pos rfl,step (s.site 13) (endRow live)]
  simp
private theorem innerLoop (round : n<r.times) (left : Nat) (h : i+(left+1)=r.width) :
    go (k+6*(left+1)) 8 (hdr)=go k 14 (r.inner n r.width) := by
  induction left generalizing i with
  | zero =>
    change i+1=r.width at h
    rw [one s round (by omega),h,if_pos (Nat.le_refl _)]
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,one s round (by omega),if_neg (by omega)]
    exact ih (by omega)
private theorem middle (round : n<r.times) :
    go (k+2) 14 (r.inner n r.width)=go k (if r.times≤n+1 then 16 else 7) (r.nextOuter n) := by
  rw [step (s.site 14) bump,if_pos rfl,step (s.site 15) (completed round)]
  simp
omit s in
private theorem begin_ : runOp r.policy (r.outer n pos) r.after (.set 9 (.lit 0))=
    .ok ⟨true,r.inner n 0,r.after⟩ := rfl
def price (r : Request) := 3+6*r.width
private theorem cycle (round : n<r.times) (width : r.width>0) :
    go (k+price r) 7 (r.outer n pos)=go k (if r.times≤n+1 then 16 else 7) (r.nextOuter n) := by
  have eq : k+price r=k+2+6*(r.width-1+1)+1 := by unfold price;omega
  rw [eq,step (s.site 7) begin_,if_pos rfl,innerLoop s round _ (by omega),middle s round]
theorem outerLoop (width : r.width>0) (left : Nat) (h : n+(left+1)=r.times) :
    go (k+price r*(left+1)) 7 (r.outer n pos)=go k 16 (r.outer r.times (word_ r.width)) := by
  induction left generalizing n pos with
  | zero =>
    change n+1=r.times at h
    rw [Nat.mul_one,cycle s (by omega) width,Request.nextOuter,h,if_pos (Nat.le_refl _)]
  | succ left ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,cycle s (by omega) width,if_neg (by omega)]
    exact ih (by omega)
private theorem exit :
    Returns p r.policy 1 ⟨q,16,r.outer r.times (word_ r.width)⟩ r.after true (r.args r.vector) r.after := by
  refine ⟨_,ret (s.site 16),?_⟩
  rw [←r.finish];rfl
omit s in
private theorem beginOuter : runOp r.policy r.start r.after (.set 8 (.lit 0))=
    .ok ⟨true,r.outer 0 none,r.after⟩ := rfl
theorem execute (nonzero : r.total≠0) :
    Returns p r.policy (2+9*r.total) ⟨q,6,r.start⟩ r.after true (r.args r.vector) r.after := by
  have width : r.width>0 := Nat.pos_of_ne_zero (fun e=>nonzero (by simp [total,e]))
  have times : r.times>0 := Nat.pos_of_ne_zero (fun e=>nonzero (by simp [total,e]))
  have bound : price r*(r.times-1+1)≤9*r.total := by
    have := Nat.mul_le_mul_right r.times (show price r≤9*r.width by unfold price; omega)
    simpa [total,show r.times-1+1=r.times by omega,Nat.mul_assoc] using this
  have run := outerLoop (p:=p) (pos:=none) (n:=0) (k:=1) s width (r.times-1) (by omega)
  have done := (exit (p:=p) (r:=r) s).before ((step (s.site 6) beginOuter).trans run)
  exact done.extend (by omega)
end Repeat
end Cloning

end Vive.Core.Reference.Library.Collection
