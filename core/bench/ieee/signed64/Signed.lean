-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.Run

/-! Recover the instruction witness from the ordinary library. The
    theorem executes those instructions for every two's-complement word. -/
namespace Vive.Core.SignedConversion
open Reference

def rounded (w : UInt64) : IEEE.Raw .binary64 := IEEE.ofInt .binary64 w.toBitVec.toInt

private def bitcast : IntOp := ⟨.bits,IntDomain.word.rep,.full ⟨true,.u64⟩⟩

private theorem bits_value (w : UInt64) : bitcast.eval w 0 = some w := by
  change some (intWord ((IntRep.mk true .u64).decode (intWord ((IntRep.mk false .u64).decode w)))) = _
  rw [IntRep.encode_decode64,IntRep.encode_decode64]

private def body : Array Instr := #[
  .step (.scalar 2 (.integer bitcast (.reg 0) (.lit 0))) 1 1,
  .step (.scalar 1 (.ofInt .binary64 ⟨true,.u64⟩ (.reg 2))) 2 2,
  .ret true]

private def matchesBody (d : CheckedProc) : Option (PLift (d.code = body)) :=
  match found : d.code.toList with
  | [.step (.scalar 2 (.integer ⟨.bits,⟨false,.u64⟩,dst⟩ (.reg 0) (.lit 0))) 1 1,
     .step (.scalar 1 (.ofInt .binary64 ⟨true,.u64⟩ (.reg 2))) 2 2, .ret true] =>
    if eq : dst = bitcast.dst then
      some ⟨by apply Array.toList_inj.mp; rw [found,eq]; rfl⟩
    else none
  | _ => none

private def checked := (Vive.Compiler.fromFiles {texts := [("int_float.vive", include_str "../../../std/int_float.vive")]}).toOption

#guard checked.any (fun p => p.procs.length == 1 &&
  p.procs[0]!.decl.name == "i64_to_f64" && (matchesBody p.procs[0]!).isSome)

private def input (w : UInt64) : Slots := #[some (.word w),none,none]

private def output (w : UInt64) : Slots :=
  #[some (.word w),some (.fp .binary64 (rounded w)),some (.word w)]

/-- Execution returns the rounded signed integer, preserves its input
    and leaves arbitrary memory unchanged under every allocation policy. -/
theorem execution (p : Checked) (d : CheckedProc) (h : d.code = body)
    (policy : RunPolicy) (mem : Memory) (w : UInt64) :
    Machine.exec p policy 3 ⟨d,0,input w⟩ [] mem = .ok (.returned true (output w),mem) := by
  have held : integerValue bitcast.dst w = .word w := rfl
  simp [Machine.exec,Machine.advance,h,body,runOp,scalarResult,input,output,readInteger,liveAt,
    bits_value,held,IntRep.decode_i64,rounded,bind,Except.bind,pure,Except.pure]

theorem zero_bits : rounded 0 = BitVec.ofNat 64 0 := by rfl

#guard rounded 0x8000000000000000 == BitVec.ofNat 64 0xc3e0000000000000

end Vive.Core.SignedConversion

#print axioms Vive.Core.SignedConversion.execution
#print axioms Vive.Core.SignedConversion.zero_bits
