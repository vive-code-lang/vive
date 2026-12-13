-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Transfer.Loop
import Vive.Core.Reference.Library.Adapter.Binding

/-! Each side of a byte-range copy has its own offset. Test both
    mathematical endpoints, including for a zero-length copy. -/
namespace Vive.Core.Reference.Library.ByteCopy.Window
open Machine CopyBytes

def child (v : ByteView) (i n : Nat) : ByteView :=
  ⟨v.region,if n = 0 then v.start else v.start+i,n⟩

theorem window (v : ByteView) (i n : Nat) :
    v.window i n = if i+n ≤ v.length then some (child v i n) else none := by
  by_cases h : i+n ≤ v.length <;> simp [ByteView.window,child,h,Nat.lt_of_not_ge]

private theorem backed (ready : Backed m v) (fit : i+n ≤ v.length) : Backed m (child v i n) := by
  refine ⟨ready.region,?_⟩
  have := ready.extent
  simp only [child]; split <;> omega

private theorem separated (apart : Separated a b) (fit : i+n ≤ a.length) (room : j+n ≤ b.length) :
    Separated (child a i n) (child b j n) := by
  rcases apart with h | h | h
  · exact .inl h
  · right; left; simp only [child]; split <;> omega
  · right; right; simp only [child]; split <;> omega

structure Request extends Transfer.Request where
  read : UInt64
  write : UInt64
  count : UInt64

namespace Request
variable (r : Request)
abbrev width := r.count.toNat
def args : Slots := #[Bytes.view r.src,Bytes.view r.dst,word r.read,word r.write,word r.count]
def ok := decide (r.read.toNat+r.width ≤ r.src.length ∧ r.write.toNat+r.width ≤ r.dst.length)
def input := child r.src r.read.toNat r.width
def output := child r.dst r.write.toNat r.width
def copied := copyField r.input r.output r.mem 0 r.width
def spec : Adapter.Call :=
  ⟨r.args,r.mem,r.policy,if r.ok then r.width else 0,r.ok,r.args,if r.ok then r.copied else r.mem⟩
def paired (fit : r.ok) : Transfer.Request where
  src := r.input
  dst := r.output
  source := r.count.toNat_lt
  target := r.count.toNat_lt
  mem := r.mem
  policy := r.policy
  readable := backed r.readable (of_decide_eq_true fit).1
  live := backed r.live (of_decide_eq_true fit).2
  writable := r.writable
  apart := separated r.apart (of_decide_eq_true fit).1 (of_decide_eq_true fit).2
theorem pair_ok (fit : r.ok) : (r.paired fit).ok := decide_eq_true (Nat.le_refl _)

theorem snapshot (layout : ByteLayout) (size : layout.bytes = r.width) :
    RepeatedStores.writeField r.dst r.mem r.write.toNat (r.src.wordAt r.mem r.read.toNat layout) layout = r.copied := by
  simp only [copied,input,output,child,←size,copyField,RepeatedStores.writeField,Nat.add_zero]
  cases layout <;> simp [ByteLayout.bytes,writeBytes,lane_roundtrip]

end Request
end Vive.Core.Reference.Library.ByteCopy.Window
