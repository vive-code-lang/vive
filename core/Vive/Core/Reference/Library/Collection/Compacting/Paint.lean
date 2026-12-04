-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Compacting.Opening
import Vive.Core.Reference.Library.ByteCopy.Code

/-! A word fill writes every index of a half-open interval.
    The indexed description also covers a lookup beyond the
    last initialized resident. -/
namespace Vive.Core.Reference.Library.Collection

namespace Compacting

namespace Words
def paint (xs : Array α) (a : Nat) (v : α) : Nat → Array α
  | 0 => xs
  | n+1 => paint (xs.setIfInBounds a v) (a+1) v n
@[simp] theorem size (n : Nat) (xs : Array α) (a) (v : α) : (paint xs a v n).size=xs.size := by
  induction n generalizing xs a with
  | zero => rfl
  | succ n ih => simp [paint,ih]
theorem painted (n : Nat) (xs : Array α) (a) (v : α) (h : a+n≤xs.size) (i : Nat) :
    (paint xs a v n)[i]?=if a≤i ∧ i<a+n then some v else xs[i]? := by
  induction n generalizing xs a with
  | zero => simp only [paint,Nat.add_zero,if_neg (by omega : ¬(a≤i ∧ i<a))]
  | succ n ih =>
    have inBounds : a<xs.size := by omega
    rw [paint,ih _ _ (by simp; omega)]
    by_cases now : i=a
    · subst i; simp [inBounds]
    · have later : (a+1≤i ∧ i<a+1+n)=(a≤i ∧ i<a+(n+1)) := propext (by omega)
      simp only [later]
      simp [now,Ne.symm now]
structure Fill where
  start : Start
  value : UInt64
namespace Fill
variable (r : Fill)
abbrev lo := r.start.low.toNat
abbrev hi := r.start.high.toNat
abbrev data := r.start.data
abbrev mem := r.start.mem
abbrev policy := r.start.policy
abbrev ok := r.start.valid false
def width := r.hi-r.lo
def result := if r.ok then paint r.data r.lo (.word r.value) r.width else r.data
def args (xs : Array Value) : Slots :=
  #[some (.buffer r.start.cap xs),word r.start.low,word r.start.high,word r.value]
def spec : Adapter.Call := ⟨r.args r.data,r.mem,r.policy,r.width,decide r.ok,r.args r.result,r.mem⟩
theorem exact_index (i : Nat) :
    r.result[i]?=if r.hi≤r.data.size ∧ r.lo≤i ∧ i<r.hi then some (.word r.value) else r.data[i]? := by
  by_cases e : r.ok
  · change r.lo≤r.hi ∧ r.hi≤r.data.size at e
    rw [result,if_pos (show r.ok from e),painted _ _ _ _ (by unfold width;omega)]
    simp [width,e.2,Nat.add_sub_of_le e.1]
  · rw [result,if_neg e,if_neg]
    change ¬(r.lo≤r.hi ∧ r.hi≤r.data.size) at e
    omega
end Fill

def code : List Instr := [
  .step (.len 4 0) 1 1,.step (.cmp .le (.reg 1) (.reg 2)) 2 10,
  .step (.cmp .le (.reg 2) (.reg 4)) 3 10,.step (.set 5 (.reg 1)) 4 4,
  .step (.cmp .lt (.reg 5) (.reg 2)) 5 9,.step (.set 6 (.reg 3)) 6 6,
  .step (.exchange 0 (.reg 5) 6) 7 10,.step (.bin .add 5 (.reg 5) (.lit 1)) 8 8,
  .jump 4,.ret true,.ret false]
abbrev Shape (q : CheckedProc) := Body q code 3
def slots (r : Fill) (xs : Array Value) (i last : Option Value) :=
  #[some (Value.buffer r.start.cap xs),word r.start.low,word r.start.high,word r.value,word r.data.size.toUInt64,i,last]
def work (r : Fill) (xs : Array Value) (i : Nat) := slots r xs (word i.toUInt64)
def measured (r : Fill) := slots r r.data none none
variable {r : Fill} {xs : Array Value} {i : Nat}
local notation "op" => runOp r.policy
theorem inRange (h : i≤r.hi) : op (work r xs i last) r.mem (.cmp .lt (.reg 5) (.reg 2))=
    .ok ⟨decide (i<r.hi),work r xs i last,r.mem⟩ := by
  have a : readArg (work r xs i last) (.reg 5)=.ok i.toUInt64 := rfl
  have b : readArg (work r xs i last) (.reg 2)=.ok r.hi.toUInt64 := by simp [Fill.hi];rfl
  have fits := r.start.high.toNat_lt
  simp only [runOp,a,b,cmp_lt (Nat.lt_of_le_of_lt h fits) fits,bind,Except.bind,pure,Except.pure]
theorem load : op (work r xs i last) r.mem (.set 6 (.reg 3))=
    .ok ⟨true,work r xs i (word r.value),r.mem⟩ := rfl
theorem write (h : i<xs.size) (fits : i<2^64) :
    op (work r xs i (word r.value)) r.mem (.exchange 0 (.reg 5) 6)=
      .ok ⟨true,work r (xs.setIfInBounds i (.word r.value)) i (some xs[i]),r.mem⟩ := by
  let w := work r xs i (word r.value)
  have a : liveAt w 0=.ok (.buffer r.start.cap xs) := rfl
  have b : readBuffer w 0=.ok (r.start.cap,xs) := rfl
  have c : readArg w (.reg 5)=.ok i.toUInt64 := rfl
  have d : liveAt w 6=.ok (.word r.value) := rfl
  change op w _ _=_
  simp only [runOp,a,b,c,d,UInt64.toNat_ofNat_of_lt' fits,IndexedBuffer.exchange,h,↓reduceDIte,bind,Except.bind,pure,Except.pure]
  simp only [Array.setIfInBounds,h,↓reduceDIte];rfl
theorem bump : op (work r xs i last) r.mem (.bin .add 5 (.reg 5) (.lit 1))=
    .ok ⟨true,work r xs (i+1) last,r.mem⟩ := by
  have a : readArg (work r xs i last) (.reg 5)=.ok i.toUInt64 := rfl
  have b : readArg (work r xs i last) (.lit 1)=.ok 1 := rfl
  have eq : IR.Bin.add.eval i.toUInt64 1=(i+1).toUInt64 := by simp [IR.Bin.eval]
  simp only [runOp,a,b,eq,bind,Except.bind,pure,Except.pure];rfl
end Words
end Compacting

end Vive.Core.Reference.Library.Collection
