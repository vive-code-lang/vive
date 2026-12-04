-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Paint

/-! The allocated word-fill loop executes five instructions
    per initialized resident. Both endpoint checks precede
    the first exchange. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Words
variable {r : Fill} {xs : Array Value} {i n : Nat} {p : Checked} {q : CheckedProc} (s : Shape q)
local notation "go" => run p r.policy q r.mem
local notation "op" => runOp r.policy
private theorem ordered : op (measured r) r.mem (.cmp .le (.reg 1) (.reg 2))=
    .ok ⟨decide (r.lo≤r.hi),measured r,r.mem⟩ := rfl
private theorem limit : op (measured r) r.mem (.cmp .le (.reg 2) (.reg 4))=
    .ok ⟨decide (r.hi≤r.data.size),measured r,r.mem⟩ := by
  have eq : IR.Cmp.le.eval r.start.high r.data.size.toUInt64=decide (r.hi≤r.data.size) := by
    simpa [Fill.hi] using cmp_le r.start.high.toNat_lt r.start.bound
  rw [←eq]; rfl
private theorem init : op (measured r) r.mem (.set 5 (.reg 1))=.ok ⟨true,work r r.data r.lo none,r.mem⟩ := by
  simp only [work,Fill.lo,UInt64.ofNat_toNat];rfl
include s
private theorem one (live : i<r.hi) (h : i<xs.size) :
    go (n+5) 4 (work r xs i last)=
      go n 4 (work r (xs.setIfInBounds i (.word r.value)) (i+1) (some xs[i])) := by
  have test := inRange (r:=r) (xs:=xs) (last:=last) (Nat.le_of_lt live)
  rw [decide_eq_true live] at test
  have fits : i<2^64 := Nat.lt_trans live r.start.high.toNat_lt
  exact (step (s.site 4) test).trans ((step (s.site 5) load).trans
    ((step (s.site 6) (write h fits)).trans ((step (s.site 7) bump).trans (jump (s.site 8)))))
private theorem loop (width : Nat) (bound : i+width=r.hi) (extent : r.hi≤xs.size) :
    Returns p r.policy (2+5*width) ⟨q,4,work r xs i last⟩ r.mem true
      (r.args (paint xs i (.word r.value) width)) r.mem := by
  induction width generalizing i xs last with
  | zero =>
    have test := inRange (xs:=xs) (last:=last) (show i≤r.hi by omega)
    rw [decide_eq_false (by omega : ¬i<r.hi)] at test
    have done : Returns p r.policy 1 ⟨q,9,work r xs i last⟩ r.mem true (r.args xs) r.mem := ⟨_,ret (s.site 9),rfl⟩
    exact done.before (step (s.site 4) test)
  | succ width ih =>
    have h : i<xs.size := by omega
    have more := ih (i:=i+1) (xs:=xs.setIfInBounds i (.word r.value)) (last:=some xs[i]) (by omega) (by simpa using extent)
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact more.before (one s (by omega) h)
private theorem ready : Machine.exec p r.policy (n+1) (Machine.frame q (r.args r.data)) [] r.mem=go n 1 (measured r) := by
  rw [Machine.frame,entry_vacant_locals s.vacant]
  have calc_ : op (r.args r.data ++ Array.replicate 3 none) r.mem (.len 4 0)=.ok ⟨true,measured r,r.mem⟩ := rfl
  exact step (s.site 0) calc_
private theorem guardA : go (n+1) 1 (measured r)=go n (if r.lo≤r.hi then 2 else 10) (measured r) := by
  rw [step (s.site 1) ordered]; simp
private theorem guardB : go (n+1) 2 (measured r)=go n (if r.hi≤r.data.size then 3 else 10) (measured r) := by
  rw [step (s.site 2) limit]; simp
private theorem accepted (a : r.lo≤r.hi) (b : r.hi≤r.data.size) :
    Machine.exec p r.policy (n+4) (Machine.frame q (r.args r.data)) [] r.mem=go n 4 (work r r.data r.lo none) := by
  rw [ready s,guardA s,if_pos a,guardB s,if_pos b]
  exact step (s.site 3) init
private theorem refused (h : ¬r.ok) : Returns p r.policy 4 (Machine.frame q (r.args r.data)) r.mem false (r.args r.data) r.mem := by
  change ¬(r.lo≤r.hi ∧ r.hi≤r.data.size) at h
  have done : Returns p r.policy 1 ⟨q,10,measured r⟩ r.mem false (r.args r.data) r.mem := ⟨_,ret (s.site 10),rfl⟩
  by_cases a : r.lo≤r.hi
  · have b : ¬r.hi≤r.data.size := by omega
    have trip : Machine.exec p r.policy 4 (Machine.frame q (r.args r.data)) [] r.mem=go 1 10 (measured r) := by
      rw [ready s,guardA s,if_pos a,guardB s,if_neg b]
    exact done.before trip
  · have trip : Machine.exec p r.policy 4 (Machine.frame q (r.args r.data)) [] r.mem=go 2 10 (measured r) := by
      rw [ready s,guardA s,if_neg a]
    exact (done.extend (Nat.le_succ 1)).before trip
def build : Adapter.Implementation Fill.spec p q where
  cost := ⟨6,5⟩
  executes r := by
    change Returns p r.policy (6+5*r.width) _ _ (decide r.ok) (r.args r.result) _
    by_cases h : r.ok
    · rw [decide_eq_true h,Fill.result,if_pos h]
      change r.lo≤r.hi ∧ r.hi≤r.data.size at h
      have done := loop (r:=r) (p:=p) (i:=r.lo) (xs:=r.data) (last:=none) s r.width (Nat.add_sub_of_le h.1) h.2
      exact (done.before (accepted s h.1 h.2)).extend (by omega)
    · rw [decide_eq_false h,Fill.result,if_neg h]
      exact (refused s h).extend (by omega)
omit s
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (body? q code 3).map fun s=>build (p:=p) s.down
end Words
end Compacting

end Vive.Core.Reference.Library.Collection
