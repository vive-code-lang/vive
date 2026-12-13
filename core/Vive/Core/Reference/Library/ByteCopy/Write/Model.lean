-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Write.Loan
import Vive.Core.Reference.Library.ByteCopy.Append.Model
import Vive.Core.Reference.Library.Collection.Dense.Batch.Prepare

namespace Vive.Core.Reference.Library.ByteCopy.Write
open Collection.Dense.Batch
structure Request extends ByteCopy.Request where
  old : ByteArray
  first : UInt64
  cap : Nat
  valid : old.size ≤ cap
  fit : cap < 2^64
  source : CopyBytes.Backed mem view
  closed : mem.vacantRegions.contains (mem.regions.size-1) = false

namespace Request
variable (r : Request)
abbrev width := r.view.length
abbrev size := r.old.size
abbrev live := Loan.resident r.old
abbrev start := r.first.toNat
def stop := r.start+r.width
def byte := Bytes.byte r.mem r.view
def args (xs : Array Value) : Slots := #[some (.buffer r.cap xs),word r.first,Bytes.view r.view]
def ok := decide (r.start≤r.size ∧ r.stop≤r.cap)
def trim := if r.size<r.stop then r.size-r.start else 0
def result := r.live.extract 0 r.start ++ pack r.byte r.width ++ r.live.extract r.stop r.size
def spec : Adapter.Call :=
  ⟨r.args r.live,r.mem,r.policy,if r.ok then r.width+r.trim else 0,r.ok,r.args (if r.ok then r.result else r.live),r.mem⟩
@[simp] theorem extent : r.live.size=r.size := by simp [live,Loan.resident,size,ByteArray.size]
def prep : Prepare.Request where
  items := r.live
  cap := r.cap
  length := r.first
  stop := r.stop.toUInt64
  fit := r.fit
  valid := by rw [r.extent]; exact r.valid
  mem := r.mem
  policy := r.policy
theorem prepared (fit : r.stop<2^64) : r.prep.ok=r.ok := by
  simp only [Prepare.Request.ok,prep,extent,UInt64.toNat_ofNat_of_lt' fit,ok,start]

theorem kept : r.prep.prefix_=r.live.extract 0 r.start := by
  apply Array.toList_inj.mp
  simp [Prepare.Request.prefix_,prep,Compaction.Truncate.kept,List.extract_eq_drop_take,start]

private theorem plain (xs : List UInt8) (m : Memory) :
    Compaction.Truncate.discard m (xs.map Value.octet)=m := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simpa [Compaction.Truncate.discard,release] using ih
theorem after : r.prep.after=r.mem := by
  change Compaction.Truncate.discard r.mem ((r.old.data.map Value.octet).toList.drop r.start)=_
  rw [Array.toList_map,←List.map_drop,plain]

def add : Append.Request where
  toRequest := r.toRequest
  dst := ⟨r.cap,r.prep.prefix_⟩
  valid := by
    change r.prep.prefix_.size ≤ r.cap ∧ r.cap ≤ 2^64-1
    have lo : r.size ≤ r.cap := r.valid
    have := r.fit
    simp only [kept,Array.size_extract,extent]; omega

theorem growing (big : r.size<r.stop) (yes : r.ok) :
    r.add.fits ∧ r.add.items r.width=r.result := by
  obtain ⟨lo,hi⟩ := of_decide_eq_true yes
  constructor
  · apply decide_eq_true
    change r.prep.prefix_.size+r.width ≤ r.cap
    rw [kept,Array.size_extract,extent,Nat.min_eq_left lo]
    exact hi
  · change r.prep.prefix_ ++ pack r.byte r.width = _
    rw [kept,result,Array.extract_empty_of_size_le_start (start:=r.stop) (by rw [extent]; omega),Array.append_empty]

def offset := if r.width=0 then 0 else r.start
def overwrite (inside : r.stop≤r.size) : Transfer.Request where
  src := r.view
  dst := Loan.window r.mem r.offset r.width
  source := r.sized
  target := r.sized
  mem := Loan.issued r.mem r.old
  policy := r.policy
  readable := Loan.readable r.source
  live := Loan.live (by change r.offset+r.width≤r.size;unfold offset;split <;> unfold stop at inside <;> omega)
  writable := rfl
  apart := Loan.apart r.source
def written := CopyBytes.writeBytes r.old r.start r.byte r.width
theorem inPlace (inside : r.stop≤r.size) :
    (r.overwrite inside).copied r.width = Loan.issued r.mem r.written ∧ Loan.resident r.written=r.result :=
  by
    have eq : CopyBytes.writeBytes r.old r.offset r.byte r.width = r.written := by
      by_cases e : r.width=0 <;> simp [offset,written,e,CopyBytes.writeBytes]
    exact ⟨(Loan.copied r.source).trans (congrArg (Loan.issued r.mem) eq),Loan.snapshot _ _ _ inside⟩
end Request
end Vive.Core.Reference.Library.ByteCopy.Write
