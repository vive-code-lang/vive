-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Values
import ViveProofs.Arithmetic.BFloat16.Result
import Vive.Core.Reference.Library.ByteIO.Field
import Vive.Core.Reference.Library.Call
import Vive.Core.Reference.Library.Body

/-! A conversion row is a sequence of complete little-endian
    fields in two disjoint byte windows. Its mathematical image
    is a pointwise map of the numerical scalar conversion. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Numbers.Rows
open Reference Reference.Library

inductive Format where | widen (canonical : Bool) | narrow | flush | widenFlush
namespace Format
def small : Format → Bool | .widen _ | .widenFlush => true | .narrow | .flush => false
def fn : Format → UInt64 → Nat
  | .widen b => Arithmetic.BFloat16.wideWord b
  | .widenFlush => Arithmetic.BFloat16.wideFlushWord
  | .narrow => Arithmetic.BFloat16.narrowWord
  | .flush => Arithmetic.BFloat16.flushWord
def layout (wide : Bool) := if wide then ByteLayout.u32le else ByteLayout.u16le
def bytes (wide : Bool) := if wide then 4 else 2
def shift (wide : Bool) := if wide then (2 : UInt64) else 1
def read (f : Format) := layout (!f.small)
def write (f : Format) := layout f.small
def input (f : Format) := bytes (!f.small)
def output (f : Format) := bytes f.small
def big (f : Format) := if f.small then 0 else 1
def little (f : Format) := if f.small then 1 else 0
def scalar (f : Format) := one (result f.fn)
def scalar? (f : Format) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation f.scalar p q) :=
  match f with
  | .widen b=>one? (Arithmetic.BFloat16.widen_law b) p q
  | .widenFlush=>one? Arithmetic.BFloat16.widen_flush_law p q
  | .narrow=>one? Arithmetic.BFloat16.narrow_law p q
  | .flush=>one? Arithmetic.BFloat16.flush_law p q
theorem fits (f : Format) (x) : f.fn x<Endian.radix f.write.bytes := by
  cases f <;> exact BitVec.isLt _
theorem stored (f : Format) (x) : (f.fn x).toUInt64≤f.write.maxValue := by
  have b := f.fits x
  have k : Endian.radix f.write.bytes≤2^64 := by
    unfold write; cases f.small <;> decide
  rw [ByteIO.Field.range,UInt64.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le b k)];exact b
@[simp] theorem read_width (f : Format) : f.read.bytes=f.input := by cases f <;> rfl
@[simp] theorem write_width (f : Format) : f.write.bytes=f.output := by cases f <;> rfl
end Format
open Interleaving (covers Confined)
def apart (w v : ByteView) := ∀ r i,covers w r i → ¬covers v r i
structure Windows where
  src : ByteView
  dst : ByteView
  policy : RunPolicy
  mem : Memory
  srcSize : src.length<2^64
  dstSize : dst.length<2^64
  dstLive : Bytes.Backed mem dst
  external : dst.external
  separate : apart src dst
namespace Windows
variable (r : Windows) (f : Format)
def wide := if f.small then r.dst.length else r.src.length
def half := if f.small then r.src.length else r.dst.length
def count := r.wide f / 4
def ready := r.wide f % 4=0 ∧ r.half f=r.count f*2
instance : Decidable (r.ready f) := inferInstanceAs (Decidable (_∧_))
theorem exact (n : Nat) : r.ready f ∧ n=r.count f ↔ r.src.length=n*f.input ∧ r.dst.length=n*f.output := by
  cases f <;> simp [ready,wide,half,count,Format.small,Format.input,Format.output,Format.bytes] <;> omega
theorem wide_size : r.wide f<2^64 := by cases f <;> first | exact r.dstSize | exact r.srcSize
theorem half_size : r.half f<2^64 := by cases f <;> first | exact r.dstSize | exact r.srcSize
theorem count_size : r.count f<2^64 := by have := r.wide_size f;unfold count;omega
theorem input (ok : r.ready f) (h : i<r.count f) : i*f.input+f.read.bytes≤r.src.length := by
  rw [Format.read_width,(r.exact f _).mp ⟨ok,rfl⟩ |>.1,←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h
theorem output (ok : r.ready f) (h : i<r.count f) : i*f.output+f.write.bytes≤r.dst.length := by
  rw [Format.write_width,(r.exact f _).mp ⟨ok,rfl⟩ |>.2,←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ h
def number (i : Nat) := r.src.wordAt r.mem (i*f.input) f.read
def convert (i) := (f.fn (r.number f i)).toUInt64
def writes (value : Nat → UInt64) : Nat → Memory
  | 0=>r.mem
  | i+1=>RepeatedStores.writeField r.dst (writes value i) (i*f.output) (value i) f.write
def image := r.writes f (r.convert f)
def final := if r.ready f then r.image f (r.count f) else r.mem
def args := #[Bytes.view r.dst,Bytes.view r.src]
end Windows
def model (f : Format) (status : Windows → Bool) (out : Windows → Memory) (r : Windows) : Adapter.Call :=
  ⟨r.args,r.mem,r.policy,r.count f,status r,r.args,out r⟩
def spec (f : Format) := model f (fun r => decide (r.ready f)) (fun r => r.final f)
end Numbers.Rows

end ViveProofs.Libraries.Authored
