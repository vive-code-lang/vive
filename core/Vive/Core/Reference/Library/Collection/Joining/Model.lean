-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Repeat.Model
import Vive.Core.Reference.Library.Collection.Dense.Move
import Vive.Core.Reference.Library.Call

/-! Joining inserts the complete separator between each pair
    of adjacent rows, including empty rows. An independent
    size model counts rows and separators in natural numbers. -/
namespace Vive.Core.Reference.Library.Collection

namespace Joining

abbrev Row := Dense.Buffer
abbrev size (a : Row) := a.items.size
def weight : List Row → Nat
  | [] => 0 | r::rs => size r+weight rs
def contents (sep : List Value) : List Row → List Value
  | [] => []
  | r::rs => r.items.toList ++ (if rs.isEmpty then [] else sep) ++ contents sep rs
theorem length_ (sep : List Value) (rows : List Row) :
    (contents sep rows).length=weight rows + (rows.length-1)*sep.length := by
  induction rows with
  | nil => simp [contents,weight]
  | cons r rs ih =>
    rw [contents,List.length_append,List.length_append,ih,weight]
    cases rs <;> simp [Nat.succ_mul] <;> omega
theorem concat (rows : List Row) : contents [] rows=(rows.map (·.items.toList)).flatten := by
  induction rows <;> simp_all [contents]
theorem interleaved (rows : List Row) (sep : List Value) :
    contents sep rows=List.intercalate sep (rows.map (·.items.toList)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [contents,ih]
    cases rs <;> simp [List.intercalate,List.intersperse,List.append_assoc]
structure Rows extends Boundary.Slice where
  entries : List Row
  count : entries.length=data.size
  at_ : ∀ i : Nat,data[i]?=(entries[i]?).map Dense.box
  sized : ∀ x∈entries,size x<2^64
namespace Rows
variable (s : Rows)
abbrev len := s.entries.length
def value := Store.slice s.data
theorem small : s.len<2^64 := by unfold len;rw [s.count];exact s.fits
theorem head (drop : s.entries.drop i=x::xs) : s.data[i]?=some (Dense.box x) := by
  have e : s.entries[i]?=some x := by simpa using congrArg List.head? drop
  rw [s.at_,e];rfl
theorem below (drop : s.entries.drop i=x::xs) : i<s.len := by
  have := congrArg List.length drop;simp at this;unfold len;omega
theorem tail (drop : s.entries.drop i=x::xs) : s.entries.drop (i+1)=xs := by rw [←List.drop_drop,drop];rfl
theorem resident (drop : s.entries.drop i=x::xs) : size x<2^64 :=
  s.sized x (List.mem_of_mem_drop (by rw [drop];simp : x∈s.entries.drop i))
end Rows
structure Measure where
  src : Rows
  gap : UInt64
namespace Measure
variable (r : Measure)
abbrev count := r.src.len
abbrev extra := r.count-1
def overhead := r.extra*r.gap.toNat
def total := r.overhead+weight r.src.entries
def high := IR.Bin.mulHi.eval r.extra.toUInt64 r.gap
theorem fits : r.extra<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.src.small
theorem high_zero : (r.high==0)=decide (r.overhead<2^64) := by
  have lt : r.overhead<2^64*2^64 := Nat.mul_lt_mul_of_lt_of_lt r.fits r.gap.toNat_lt
  have n : r.high.toNat=r.overhead/2^64 := by
    unfold high; rw [IR.Bin.eval,UInt64.toNat_ofNat_of_lt' r.fits]
    exact UInt64.toNat_ofNat_of_lt' ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,←UInt64.toNat_inj,UInt64.toNat_zero,n]
  omega
theorem mult : IR.Bin.mul.eval r.extra.toUInt64 r.gap=r.overhead.toUInt64 := by simp [IR.Bin.eval,overhead]
def okay := decide (r.total<2^64)
def args (v : Option Value) := #[some r.src.value,word r.gap,v]
def out := if r.okay then word r.total.toUInt64 else none
def spec : Adapter.Call := ⟨r.args none,r.src.mem,r.src.policy,r.count,r.okay,r.args r.out,r.src.mem⟩
end Measure

def cells (s : Subarray Value) := (IndexedBuffer.materialize s).toList
theorem extent (s : Subarray Value) : (cells s).length=s.size := by
  cases s; simp [cells,IndexedBuffer.materialize,Subarray.size];omega
theorem getCell (s : Subarray Value) (i : Nat) : (cells s)[i]?=s[i]? := by
  by_cases h : i<s.size
  · rw [getElem?_pos s i h,getElem?_pos (cells s) i (by rw [extent];exact h)]
    simp [cells,IndexedBuffer.materialize];rfl
  · rw [getElem?_neg s i h,getElem?_neg (cells s) i (by rw [extent];exact h)]
structure Request where
  rows : Rows
  sep : Subarray Value
  bound : sep.size<2^64
namespace Request
variable (r : Request) (m : Bool)
def gap := if m then cells r.sep else []
def measures := Measure.mk r.rows (r.gap m).length.toUInt64
def xs := contents (r.gap m) r.rows.entries
def total := (r.xs m).length
def result := if r.total m<2^64 then Reference.request r.rows.policy r.rows.mem (r.total m) else (false,r.rows.mem)
def ok := (r.result m).1
def after := (r.result m).2
theorem small : (r.gap m).length<2^64 := by cases m <;> simp [gap,extent,r.bound]
theorem measured : (r.measures m).total=r.total m := by
  unfold total xs
  rw [length_,Measure.total,Measure.overhead]
  simp [measures,UInt64.toNat_ofNat_of_lt' (r.small m),Nat.add_comm]
def args (dest : Option Value) := if m then #[some r.rows.value,some (Store.slice r.sep),dest] else #[some r.rows.value,dest]
def vector (xs : List Value) := Value.buffer (r.total m) xs.toArray
def call (v : Value) : Adapter.Call :=
  ⟨r.args m none,r.rows.mem,r.rows.policy,r.rows.len,r.ok m,r.args m (if r.ok m then some v else none),r.after m⟩
def spec := r.call m (r.vector m (r.xs m))
theorem fits (h : r.ok m) : r.total m<2^64 := by
  by_cases a : r.total m<2^64
  · exact a
  · simp [ok,result,a] at h
end Request
end Joining

end Vive.Core.Reference.Library.Collection
