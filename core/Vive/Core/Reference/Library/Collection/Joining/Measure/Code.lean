-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Model

/-! The checked length worker inspects one row at a time
    after multiplying the gap width by the number of gaps.
    The loan ends before advancing to the next row. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Measure

def code : List Instr := [
  .step (.len 3 0) 1 1,.step (.cmp .eq (.reg 3) (.lit 0)) 2 4,.step (.set 2 (.lit 0)) 3 3,.ret true,
  .step (.bin .sub 5 (.reg 3) (.lit 1)) 5 5,.step (.bin .mulHi 6 (.reg 5) (.reg 1)) 6 6,
  .step (.cmp .eq (.reg 6) (.lit 0)) 7 20,.step (.bin .mul 4 (.reg 5) (.reg 1)) 8 8,
  .step (.set 7 (.lit 0)) 9 9,.step (.cmp .lt (.reg 7) (.reg 3)) 10 18,
  .step (.borrowCell 8 0 (.reg 7)) 11 20,.step (.len 9 8) 12 12,.step (.drop 8) 13 13,
  .step (.bin .add 10 (.reg 4) (.reg 9)) 14 14,.step (.cmp .le (.reg 4) (.reg 10)) 15 20,
  .step (.set 4 (.reg 10)) 16 16,.step (.bin .add 7 (.reg 7) (.lit 1)) 17 17,.jump 9,
  .step (.set 2 (.reg 4)) 19 19,.ret true,.ret false]
abbrev Shape (q) := Body q code 8
abbrev val (n : Nat) := word n.toUInt64
def start (r : Measure) (n gaps high acc : Option Value := none) :=
  #[some r.src.value,word r.gap,none,n,acc,gaps,high,none,none,none,none]
def work (r : Measure) (i a : Nat) (l z : Option Value) (loan : Option Value := none) :=
  #[some r.src.value,word r.gap,none,val r.count,val a,val r.extra,word r.high,val i,loan,l,z]
def borrowed (x : Row) := some (Value.reference (Dense.box x))
variable {r : Measure} {i a k : Nat} {x : Row} {xs : List Row}
local notation "m" => r.src.mem
local notation "op" => runOp r.src.policy
theorem more (h : i ≤ r.count) :
    op (r.work i a l z) m (.cmp .lt (.reg 7) (.reg 3)) =
      .ok ⟨decide (i < r.count),r.work i a l z,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h r.src.small) r.src.small]
  rfl
theorem loan (t : r.src.entries.drop i=x::xs) :
    op (r.work i a l z) m (.borrowCell 8 0 (.reg 7))=.ok ⟨true,r.work i a l z (borrowed x),m⟩ := by
  exact r.src.loan (s:=r.work i a l z) (dst:=8) (idx:=7) t rfl rfl
theorem read_ : op (r.work i a l z (borrowed x)) m (.len 9 8)=.ok ⟨true,r.work i a (val (size x)) z (borrowed x),m⟩ := rfl
theorem end_ : op (r.work i a l z (borrowed x)) m (.drop 8)=.ok ⟨true,r.work i a l z,m⟩ := by
  exact loan_drop (show liveAt (r.work i a l z (borrowed x)) 8 = .ok (.reference (Dense.box x)) by rfl)
theorem add : op (r.work i a (val k) z) m (.bin .add 10 (.reg 4) (.reg 9))=
    .ok ⟨true,r.work i a (val k) (val (a+k)),m⟩ := by
  have eq : (a+k).toUInt64=a.toUInt64+k.toUInt64 := by simp
  unfold val;rw [eq];rfl
theorem test (l : a<2^64) (h : k<2^64) :
    op (r.work i a (val k) (val (a+k))) m (.cmp .le (.reg 4) (.reg 10))=
      .ok ⟨decide (a+k<2^64),r.work i a (val k) (val (a+k)),m⟩ := by
  rw [←addition_fits l h];rfl
theorem move : op (r.work i a l (val k)) m (.set 4 (.reg 10))=.ok ⟨true,r.work i k l (val k),m⟩ := rfl
theorem bump : op (r.work i a l z) m (.bin .add 7 (.reg 7) (.lit 1))=.ok ⟨true,r.work (i+1) a l z,m⟩ := by
  have eq : (i+1).toUInt64=i.toUInt64+1 := by simp
  unfold work val;rw [eq];rfl
end Vive.Core.Reference.Library.Collection.Joining.Measure
