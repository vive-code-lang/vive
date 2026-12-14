-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Ascii.Model

namespace Vive.Core.Reference.Library.PackedKey.Ascii.Input
open Bytes.Lanes
variable (x : Input)

def bundle (s : Nat) :=
  (x.bits s ||| x.packet (s+1) ||| x.packet (s+2) ||| x.packet (s+3)) &&& Ascii.high

theorem one (seen : x.plain (8*s)) (h : x.bits s=0) : x.plain (8*(s+1)) := by
  apply x.clean seen
  intro j lt;rw [h];exact (by simp [bytes,stream,mark])

private theorem plainPacket (seen : x.plain (8*s))
    (h : ∀ i<8,flag (x.packet s) i=false) : x.plain (8*(s+1)) := by
  apply x.clean seen
  intro j lt
  change flag (x.packet s &&& mask (x.skip s)) (7-j)=false
  rw [flag_and,h _ (by omega),Bool.false_and]

theorem group (seen : x.plain (8*s)) (h : x.bundle s=0) : x.plain (8*(s+4)) := by
  have no (i) (lt : i<8) :
      flag (x.bits s) i=false ∧ flag (x.packet (s+1)) i=false ∧
      flag (x.packet (s+2)) i=false ∧ flag (x.packet (s+3)) i=false := by
    have off : flag (x.bundle s) i=false := by rw [h];simp
    unfold bundle at off
    have set_ : flag Ascii.high i=true := highSet lt
    simp only [flag_and,flag_or,set_,Bool.and_true,Bool.or_eq_false_iff] at off
    exact ⟨off.1.1.1,off.1.1.2,off.1.2,off.2⟩
  have a := x.clean seen (fun j lt=>(no (7-j) (by omega)).1)
  have b := x.plainPacket a (fun i lt=>(no i lt).2.1)
  have c := x.plainPacket b (fun i lt=>(no i lt).2.2.1)
  exact x.plainPacket c (fun i lt=>(no i lt).2.2.2)

theorem small : x.end_<2^64 := by
  unfold end_ extent hi;have:=x.limit.toNat_lt;omega

theorem present (h : x.valid) (lt : s<x.end_) : s<x.k.data.cells.size := by
  rw [x.sized];unfold end_ extent at *;have:=h.2;omega

theorem bounded (lt : s<x.end_) (nz : x.bits s≠0) : x.candidate s<2^64 := by
  have lane_ := (firstByte _ nz).1
  unfold end_ extent hi at lt
  have:=x.limit.toNat_lt
  unfold candidate;omega
end Vive.Core.Reference.Library.PackedKey.Ascii.Input
