import Vive.Compiler.Load
import Vive.Core.Run

/-! The executable guard obtains the instruction witness from the imported library source.
    The theorem executes that instruction sequence in the Core reference executor for every word. -/
namespace Vive.Core.SignedConversion
open Reference

/-- Round the mathematical signed integer's absolute value by the existing
    IEEE nearest-even operation, then attach its sign. -/
def rounded (word : UInt64) : IEEE.Raw .binary64 :=
  let z := word.toBitVec.toInt
  let magnitude := IEEE.ofWord .binary64 (UInt64.ofNat z.natAbs)
  if z < 0 then IEEE.negate .binary64 magnitude else magnitude

private theorem lower {w : UInt64} (small : w < 0x8000000000000000) :
    rounded w = IEEE.ofWord .binary64 w := by
  have low : w.toNat < 2^63 := small
  have h : 2*w.toNat < 2^64 := by omega
  have signed : w.toBitVec.toInt = (w.toNat : Int) := by
    simp [BitVec.toInt_eq_toNat_cond, h]
  have nonnegative : ¬ w.toBitVec.toInt < 0 := by omega
  unfold rounded
  rw [if_neg nonnegative,signed]
  simp

private theorem upper {w : UInt64} (high : ¬w < 0x8000000000000000) :
    rounded w = IEEE.negate .binary64 (IEEE.ofWord .binary64 (0-w)) := by
  have low : ¬ w.toNat < 2^63 := high
  have bounded : w.toNat < 2^64 := w.toNat_lt_size
  have top : ¬2*w.toNat < 2^64 := by omega
  have signed : w.toBitVec.toInt = -(↑(2^64-w.toNat : Nat) : Int) := by
    simp [BitVec.toInt_eq_toNat_cond,top]
    omega
  have negative : w.toBitVec.toInt < 0 := by omega
  have mag : UInt64.ofNat (2^64-w.toNat) = 0-w := by
    apply UInt64.toFin_inj.mp
    apply Fin.ext
    change (2^64-w.toNat) % 2^64 = (0-w).toNat
    simp [UInt64.toNat_sub]
  unfold rounded
  rw [if_pos negative,signed,Int.natAbs_neg,Int.natAbs_ofNat,mag]

private def body : Array Instr := #[
  .step (.cmp .lt (.reg 0) (.lit 0x8000000000000000)) 1 3,
  .step (.scalar 1 (.ofWord .binary64 (.reg 0))) 2 2, .ret true,
  .step (.bin .sub 2 (.lit 0) (.reg 0)) 4 4,
  .step (.scalar 3 (.ofWord .binary64 (.reg 2))) 5 5,
  .step (.scalar 1 (.neg .binary64 3)) 6 6, .ret true]

private def matchesBody (d : CheckedProc) : Option (PLift (d.code = body)) :=
  match found : d.code.toList with
  | [.step (.cmp .lt (.reg 0) (.lit 0x8000000000000000)) 1 3,
     .step (.scalar 1 (.ofWord .binary64 (.reg 0))) 2 2, .ret true,
     .step (.bin .sub 2 (.lit 0) (.reg 0)) 4 4,
     .step (.scalar 3 (.ofWord .binary64 (.reg 2))) 5 5,
     .step (.scalar 1 (.neg .binary64 3)) 6 6, .ret true] =>
    some ⟨by apply Array.toList_inj.mp; rw [found]; rfl⟩
  | _ => none

private def checked := (Vive.Compiler.fromFiles {texts := [("int_float.vive", include_str "../../../std/int_float.vive")]}).toOption

#guard checked.any (fun p => p.procs.length == 1 &&
  p.procs[0]!.decl.name == "i64_to_f64" && (matchesBody p.procs[0]!).isSome)

private def input (w : UInt64) : Slots := #[some (.word w),none,none,none]

private def output (w : UInt64) : Slots :=
  let scratch : Option Value := if w < 0x8000000000000000 then none else some (.word (0-w))
  let fp : Option Value :=
    if w < 0x8000000000000000 then none else some (.fp .binary64 (IEEE.ofWord .binary64 (0-w)))
  #[some (.word w),some (.fp .binary64 (rounded w)),scratch,fp]

/-- The checked procedure returns the rounded signed integer and the original
    input for every word, preserving arbitrary memory and allocation policy. -/
theorem execution (p : Checked) (d : CheckedProc) (h : d.code = body)
    (policy : RunPolicy) (mem : Memory) (w : UInt64) :
    Machine.exec p policy 5 ⟨d,0,input w⟩ [] mem = .ok (.returned true (output w),mem) := by
  rcases d with ⟨⟨decl,⟨ssa,code,allocation⟩⟩,unwind,occupied⟩
  change code = body at h
  subst h
  by_cases lt : w < 0x8000000000000000
  · simp [Machine.exec,Machine.advance,CheckedProc.code,body,runOp,scalarResult,input,output,readArg,liveAt,
      Vive.Core.IR.Cmp.eval,Vive.Core.IR.Bin.eval,lt,lower lt,bind,Except.bind,pure,Except.pure]
  · simp [Machine.exec,Machine.advance,CheckedProc.code,body,runOp,scalarResult,input,output,readArg,liveAt,
      Vive.Core.IR.Cmp.eval,Vive.Core.IR.Bin.eval,lt,upper lt,bind,Except.bind,pure,Except.pure] <;> rfl

theorem zero_bits : rounded 0 = BitVec.ofNat 64 0 := by rfl

#guard rounded 0x8000000000000000 == BitVec.ofNat 64 0xc3e0000000000000

end Vive.Core.SignedConversion

#print axioms Vive.Core.SignedConversion.execution
#print axioms Vive.Core.SignedConversion.zero_bits
