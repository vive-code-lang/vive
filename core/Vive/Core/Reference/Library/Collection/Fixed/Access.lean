-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Width

/-! A fixed array admits exactly one width. A row projection on
    a valid table borrows its complete interval in the flat
    buffer. The resident values may have any element type. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Reader
def supplied (r : Fixed.Input ArrayInput) := assign r r.data.vector r.data.size 0 0
def before := [some shape.ref,some data,none]
def ready := Question.cmp .eq (length cells) width
def wrap : Contract :=
  ⟨before,.branch ready (success [some shape.ref,none,some array]) (refuse before)⟩
theorem arranged (r : Fixed.Input ArrayInput) : wrap.spec (supplied r)=arrange r := by
  have small := Dense.sized r.data.valid
  have test : ready.test (supplied r) = (r.data.vector.len == r.data.size.toNat) := by
    apply Bool.eq_iff_iff.mpr
    change (r.data.vector.len.toUInt64 == r.data.size)=true ↔ _
    simp only [beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' small]
  unfold arrange
  simp only [Contract.spec,Contract.answer,wrap,Adapter.Diagram.eval,success,refuse,test]
  cases r.data.vector.len == r.data.size.toNat <;> rfl
def arrange? := Delegate.lift (c:=wrap) arrange supplied arranged
def recover := Handle.transfer array data
def unwrap? := Delegate.lift (c:=recover) unwrap (fun r => assign r r.data 0 0 0) (fun _ => rfl)
def source (r : Fixed.Input α) (s : Table) (i : UInt64 := 0) := assign r s.cells s.width s.count i
def plain (r : Fixed.Input Fixed.Source) := source r r.data.val
def item (r : Fixed.Input (Fixed.Source × UInt64)) := source r r.data.1.val r.data.2
def counted := readOnly [table.ref] 1 (yes [bits rows])
def count? := Delegate.lift (c:=counted) Fixed.count plain (fun _ => rfl)
def witness_ := readOnly [table.ref] 1 (yes [shape.ref])
def width? := Delegate.lift (c:=witness_) stride plain (fun _ => rfl)
def flat := Handle.transfer table data
def flatten? := Delegate.lift (c:=flat) flatten plain (fun _ => rfl)
def infinite : Scalar := .lit 18446744073709551615
def ratio := compute .quotient (Collection.capacity cells) width
def zero := Question.cmp .eq width 0
def capacity_ := readOnly [table.ref] 1 (.branch zero (yes [bits infinite]) (yes [bits ratio]))
private theorem divides (r : Fixed.Input Fixed.Source) :
    evaluate (plain r) ratio = (r.data.val.cells.cap / r.data.val.width.toNat).toUInt64 := by
  let t := r.data.val
  have cap : t.cells.cap < UInt64.size := Nat.lt_of_le_of_lt r.data.property.allocation.2 (by decide)
  change t.cells.cap.toUInt64 / t.width = (t.cells.cap / t.width.toNat).toUInt64
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div,UInt64.toNat_ofNat_of_lt' cap,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self ..) cap)]
theorem reserved (r : Fixed.Input Fixed.Source) : capacity_.spec (plain r)=Fixed.capacity r := by
  have eq : zero.test (plain r) = (r.data.val.width==0) := rfl
  simp only [capacity_,Contract.spec,Contract.answer,readOnly,Adapter.Diagram.eval_bind,Adapter.Diagram.eval,eq,
    beq_iff_eq,Collection.yes,Fixed.capacity,observe,Table.capacity]
  by_cases yes : r.data.val.width=0
  · rw [if_pos yes,if_pos yes]; rfl
  · rw [if_neg yes,if_neg yes,←divides]; rfl
def capacity? := Delegate.lift (c:=capacity_) Fixed.capacity plain reserved
end Reader
end Fixed

end Vive.Core.Reference.Library.Collection
