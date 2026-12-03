-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Rows
import Vive.Core.Reference.Library.Collection.Laws.Iterator

/-! Complete rows and the remainder partition the original sequence.
    Indexed rows are contiguous, disjoint, and borrow the original
    storage. The product and offset fit on every in-range access. -/
namespace Vive.Core.Reference.Library.Collection

namespace Rows
open Sequence (view)
open Laws
open Adapter (Diagram)

structure Grid where
  total : Nat
  width : Nat
namespace Grid
def count (g : Grid) := g.total/g.width
def area (g : Grid) := g.count*g.width
def short (g : Grid) := g.total%g.width
def begin (g : Grid) (reverse : Bool) := if reverse then g.short else 0
def rest (g : Grid) (reverse : Bool) := if reverse then 0 else g.area
def position (g : Grid) (reverse : Bool) (i : Nat) := g.begin reverse+i*g.width
theorem partition (g : Grid) : g.area+g.short=g.total := by
  unfold area count short; rw [Nat.mul_comm]; exact Nat.div_add_mod ..
theorem shorter (g : Grid) (h : g.width>0) : g.short<g.width := Nat.mod_lt _ h
theorem cover (g : Grid) (rev : Bool) :
    (if rev then g.rest rev=0 ∧ g.rest rev+g.short=g.begin rev ∧ g.begin rev+g.area=g.total
     else g.begin rev=0 ∧ g.begin rev+g.area=g.rest rev ∧ g.rest rev+g.short=g.total) := by
  have := g.partition
  cases rev <;> simp [rest,begin] <;> omega
theorem fits (g : Grid) (rev : Bool) : g.begin rev+g.area≤g.total ∧ g.rest rev+g.short≤g.total := by
  have := g.partition
  cases rev <;> simp [rest,begin] <;> omega
theorem disjoint (g : Grid) (rev : Bool) (lt : i<j) : g.position rev i+g.width ≤ g.position rev j := by
  have h := Nat.mul_le_mul_right g.width (show i+1≤j by omega)
  rw [Nat.succ_mul] at h
  unfold position; omega
theorem adjacent (g : Grid) (rev : Bool) (i : Nat) : g.position rev i+g.width=g.position rev (i+1) := by
  simp [position,Nat.succ_mul,Nat.add_assoc]
end Grid

def grid (r : Input) (s := view) := Grid.mk (s.len r) (index r width)
@[simp] theorem floor_eq (r : Input) (n : Scalar) : index r (floor n)=index r n/index r width := UInt64.toNat_div ..
@[simp] theorem rem_eq (r : Input) (n : Scalar) : index r (rem n)=index r n%index r width := UInt64.toNat_mod ..
theorem len_eq (h : bounded view r) : index r len=(grid r).total := atLength _ _ h
theorem whole (s : Source) (h : bounded s r) :
    index r (Collection.length s - rem (Collection.length s)) = (grid r s).area := by
  have e := atLength r s h
  have part := (grid r s).partition
  have size : index r (rem (Collection.length s))=(grid r s).short := by rw [rem_eq,e]; rfl
  change _+_ = s.len r at part
  rw [Laws.sub _ (by rw [size,e]; omega),e,size]
  omega
theorem place (back : Bool) (h : bounded view r) :
    index r (offset back)=(grid r).begin back ∧ index r (residual back)=(grid r).rest back := by
  cases back
  · exact ⟨rfl,whole view h⟩
  · constructor
    · change index r (rem len)=_; rw [rem_eq,len_eq h]; rfl
    · rfl
theorem quotient (s : Source) (h : bounded s r) :
    index r (floor (Collection.length s))=(grid r s).count := by rw [floor_eq,atLength r s h]; rfl
theorem tail (s : Source) (h : bounded s r) :
    index r (rem (Collection.length s))=(grid r s).short := by rw [rem_eq,atLength r s h]; rfl

def encoded (first width count : Nat) := Value.record [.word first.toUInt64,.record [.word width.toUInt64,.word count.toUInt64]]
theorem token_eq (r : Input) (a n : Scalar) : value r (token a n)=encoded (index r a) (index r width) (index r n) := by
  simp [token,shape,index,encoded]
def result (r : Input) (back : Bool) :=
  let g := grid r
  let shape := encoded (g.begin back) g.width g.count
  let rem := descriptor view r (g.rest back) (g.rest back + g.short)
  if g.width=0 then none else some (if back then [rem,shape] else [shape,rem])
theorem create_exact (back : Bool) (h : bounded view r) :
    (create back).spec r=observed r args 2 (result r back) := by
  obtain ⟨a,b⟩ := place back h
  have c : index r (floor len)=(grid r).count := quotient view h
  have e : index r (rem len)=(grid r).short := tail view h
  have w : index r width=(grid r).width := rfl
  have fit : (grid r).rest back+(grid r).short≤(view.view r).size := (grid r).fits back |>.2
  unfold create
  rw [read]
  simp only [Diagram.eval,Sequence.openAt,no,yes,Laws.eq,atZero,range,b,e,fit,decide_true,↓reduceIte,w]
  by_cases nz : (grid r).width=0
  · simp [result,nz]
  · cases back <;> simp [result,nz,token_eq,a,b,c,e,w]

private theorem mul (r : Input) (h : index r a * index r b < 2^64) :
    index r (Adapter.Formula.binary .mul a b) = index r a * index r b := by
  unfold index evaluate at *
  rw [Adapter.Formula.evalWith_binary]
  simp only [IR.Bin.eval,UInt64.toNat_mul,Nat.mod_eq_of_lt h]
def position (r : Input) := index r first+index r pos*index r width
def fits (r : Input) := index r first+index r count*index r width ≤ view.len r
theorem valid (h : fits r) (lt : index r pos<index r count) : position r+index r width ≤ view.len r := by
  have le := Nat.mul_le_mul_right (index r width) (show index r pos+1≤index r count by omega)
  rw [Nat.succ_mul] at le
  unfold fits position at *; omega
theorem offset_eq (h : bounded view r) (shape : fits r) (lt : index r pos<index r count) :
    index r start=position r := by
  have v := valid shape lt
  unfold position bounded at *
  have m := mul r (a:=pos) (b:=width) (by omega)
  unfold start
  rw [Laws.add r (by rw [m]; omega),m]

theorem row_exact (h : bounded view r) (shape : fits r) : get.spec r =
    observed r input 1 (if index r pos < index r count then
      some [descriptor view r (position r) (position r+index r width)] else none) := by
  unfold get; rw [read]
  by_cases lt : index r pos<index r count
  · have le : position r+index r width ≤ (view.view r).size := valid shape lt
    simp [Diagram.eval,Sequence.openAt,lt,offset_eq h shape lt,le,yes]
  · simp [Diagram.eval,lt,no]
end Rows

end Vive.Core.Reference.Library.Collection
