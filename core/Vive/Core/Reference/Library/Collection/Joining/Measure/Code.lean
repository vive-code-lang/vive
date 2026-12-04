-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Model

/-! The checked length worker inspects one row at a time
    after multiplying the gap width by the number of gaps.
    The loan ends before advancing to the next row. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining
namespace Measure

def code : List Instr := [
  .step (.len 4 0) 1 1,.step (.cmp .eq (.reg 4) (.lit 0)) 16 2,
  .step (.bin .sub 5 (.reg 4) (.lit 1)) 3 3,.step (.bin .mulHi 6 (.reg 5) (.reg 1)) 4 4,
  .step (.cmp .eq (.reg 6) (.lit 0)) 5 19,.step (.bin .mul 2 (.reg 5) (.reg 1)) 6 6,
  .step (.set 5 (.lit 0)) 7 7,.step (.cmp .lt (.reg 5) (.reg 4)) 8 17,
  .step (.borrowCell 3 0 (.reg 5)) 9 18,.step (.len 7 3) 10 10,.step (.drop 3) 11 11,
  .step (.bin .add 8 (.reg 2) (.reg 7)) 12 12,.step (.cmp .le (.reg 2) (.reg 8)) 13 18,
  .step (.set 2 (.reg 8)) 14 14,.step (.bin .add 5 (.reg 5) (.lit 1)) 15 15,
  .jump 7,.step (.set 2 (.lit 0)) 17 17,.ret true,.step (.drop 2) 19 19,.ret false]
abbrev Shape (q) := Body q code 6
abbrev val (n : Nat) := word n.toUInt64
def slots (r : Measure) (acc loan count i high len next : Option Value) :=
  #[some r.src.value,word r.gap,acc,loan,count,i,high,len,next]
def start (r : Measure) (n i high acc : Option Value := none) := r.slots acc none n i high none none
def work (r : Measure) (i a : Nat) (l z : Option Value) (loan : Option Value := none) :=
  r.slots (val a) loan (val r.count) (val i) (word r.high) l z
def borrowed (x : Row) := some (Value.reference (Dense.box x))
variable {r : Measure} {i a k : Nat} {x : Row} {xs : List Row}
local notation "m" => r.src.mem
local notation "op" => runOp r.src.policy
theorem more (h : i≤r.count) :
    op (r.work i a l z) m (.cmp .lt (.reg 5) (.reg 4))=.ok ⟨decide (i<r.count),r.work i a l z,m⟩ := by
  rw [←cmp_lt (Nat.lt_of_le_of_lt h r.src.small) r.src.small];rfl
theorem loan (t : r.src.entries.drop i=x::xs) :
    op (r.work i a l z) m (.borrowCell 3 0 (.reg 5))=.ok ⟨true,r.work i a l z (borrowed x),m⟩ := by
  let s := r.work i a l z
  have src : liveAt s 0=.ok (held false (Store.raw (f:=.slice) r.src.data)) := rfl
  have pos : readArg s (.reg 5)=.ok i.toUInt64 := rfl
  change op s _ _=_
  rw [borrow (k:=.slice) (d:=r.src.data) (share:=false) rfl src pos,UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (r.src.below t) r.src.small)]
  change Collection.borrowed _ _ _ (r.src.data[i]?)=_
  rw [r.src.head t];rfl
theorem read_ : op (r.work i a l z (borrowed x)) m (.len 7 3)=.ok ⟨true,r.work i a (val (size x)) z (borrowed x),m⟩ := rfl
theorem end_ : op (r.work i a l z (borrowed x)) m (.drop 3)=.ok ⟨true,r.work i a l z,m⟩ := by
  have v : liveAt (r.work i a l z (borrowed x)) 3=.ok (.reference (Dense.box x)) := rfl
  simp only [runOp,v,Reference.release,bind,Except.bind,pure,Except.pure];rfl
theorem add : op (r.work i a (val k) z) m (.bin .add 8 (.reg 2) (.reg 7))=
    .ok ⟨true,r.work i a (val k) (val (a+k)),m⟩ := by
  have eq : (a+k).toUInt64=a.toUInt64+k.toUInt64 := by simp
  unfold val;rw [eq];rfl
theorem test (l : a<2^64) (h : k<2^64) :
    op (r.work i a (val k) (val (a+k))) m (.cmp .le (.reg 2) (.reg 8))=
      .ok ⟨decide (a+k<2^64),r.work i a (val k) (val (a+k)),m⟩ := by
  rw [←addition_fits l h];rfl
theorem move : op (r.work i a l (val k)) m (.set 2 (.reg 8))=.ok ⟨true,r.work i k l (val k),m⟩ := rfl
theorem bump : op (r.work i a l z) m (.bin .add 5 (.reg 5) (.lit 1))=.ok ⟨true,r.work (i+1) a l z,m⟩ := by
  have eq : (i+1).toUInt64=i.toUInt64+1 := by simp
  unfold work val;rw [eq];rfl
def clear (r : Measure) (i : Nat) (l z : Option Value) :=
  r.slots none none (val r.count) (val i) (word r.high) l z
theorem reset : op (r.work i a l z) m (.drop 2)=.ok ⟨true,clear r i l z,m⟩ := by
  have v : liveAt (r.work i a l z) 2=.ok (.word a.toUInt64) := rfl
  simp only [runOp,v,Reference.release,bind,Except.bind,pure,Except.pure];rfl
end Measure
end Joining

end Vive.Core.Reference.Library.Collection
