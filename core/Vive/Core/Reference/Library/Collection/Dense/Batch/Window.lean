-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Batch.Model
import Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare

/-! Unbounded addition specifies the destination extent even when
    the checked procedure must refuse an overflowing word sum. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Batch
open Machine
structure Window where
  dst : Request
  first : UInt64

namespace Window
variable (w : Window)
abbrev start := w.first.toNat
def stop := w.start + w.dst.n
def args (xs : Array Value) : Slots := #[some (.buffer w.dst.cap xs),word w.first,some (Store.slice w.dst.data)]
def result := w.dst.items.extract 0 w.start ++ w.dst.copied ++ w.dst.items.extract w.stop w.dst.items.size
def prepare : Prepare.Request where
  length := w.first
  stop := w.stop.toUInt64
  items := w.dst.items
  cap := w.dst.cap
  fit := w.dst.fit
  valid := w.dst.valid
  mem := w.dst.mem
  policy := w.dst.policy
def ok := decide (w.start ≤ w.dst.items.size ∧ w.stop ≤ w.dst.cap)
def trim := w.ok && decide (w.dst.items.size < w.stop)
def spec : Adapter.Call :=
  ⟨w.args w.dst.items,w.dst.mem,w.dst.policy,if w.trim then w.dst.items.size-w.start else 0,
    w.ok,w.args (if w.ok then w.result else w.dst.items),if w.trim then w.prepare.after else w.dst.mem⟩

theorem prepared (fit : w.stop < 2^64) : w.prepare.ok = w.ok := by
  simp only [prepare,Prepare.Request.ok,UInt64.toNat_ofNat_of_lt' fit,ok,start]
theorem beyond (big : w.dst.items.size < w.stop) : w.result = w.prepare.prefix_ ++ w.dst.copied := by
  have prefix_ : w.dst.items.extract 0 w.start = w.prepare.prefix_ := by
    apply Array.toList_inj.mp
    simp [Prepare.Request.prefix_,prepare,Compaction.Truncate.kept,List.extract_eq_drop_take,start]
  rw [result,prefix_,Array.extract_empty_of_size_le_start (Nat.le_of_lt big),Array.append_empty]

end Window
end Vive.Core.Reference.Library.Collection.Dense.Batch
