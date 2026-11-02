import Vive.Compiler.Load
import Vive.Core.Run

/-! The declaration is parsed and checked from the same Vive module used by the
    muxer. The executable certificate connects its code to the sequence below.
    The kernel proof runs Machine.exec on that sequence for arbitrary words,
    allocation policy and memory. -/
namespace Vive.Core.MatroskaPosition
open Reference

private def checked : Checked :=
  (do
    let source ← Source.parse (include_str "position.vive") (some "position.vive")
    return (← Compiler.check [source]).graph).toOption.get!

private def body : Array Instr := #[
  .step (.cmp .le (.reg 0) (.reg 1)) 1 5,
  .step (.bin .sub 3 (.reg 1) (.reg 0)) 2 2,
  .step (.cmp .le (.lit 8) (.reg 3)) 3 5,
  .step (.bin .sub 2 (.reg 3) (.lit 8)) 4 4,
  .ret true, .ret false]

private def certificate (d : CheckedProc) : Option (PLift (d.code = body)) :=
  match h : d.code.toList with
  | [.step (.cmp .le (.reg 0) (.reg 1)) 1 5,
     .step (.bin .sub 3 (.reg 1) (.reg 0)) 2 2,
     .step (.cmp .le (.lit 8) (.reg 3)) 3 5,
     .step (.bin .sub 2 (.reg 3) (.lit 8)) 4 4,
     .ret true, .ret false] =>
      some ⟨by apply Array.toList_inj.mp; rw [h]; rfl⟩
  | _ => none

-- The checked source must supply the machine code to which the theorem applies.
#guard checked.procs[0]!.decl.name == "ebml_payload_offset" && (certificate checked.procs[0]!).isSome

private def slots (at_ target : UInt64) (pos delta : Option UInt64 := none) : Slots :=
  #[some (.word at_), some (.word target), pos.map Value.word, delta.map Value.word]

theorem execution (p : Checked) (d : CheckedProc) (h : d.code = body)
    (policy : RunPolicy) (m : Memory) (at_ target : UInt64) :
    Machine.exec p policy 5 ⟨d, 0, slots at_ target⟩ [] m = .ok
      ((if at_ ≤ target then
          if (8 : UInt64) ≤ target-at_ then
            Machine.Stop.returned true (slots at_ target (some (target-at_-8)) (some (target-at_)))
          else Machine.Stop.returned false (slots at_ target none (some (target-at_)))
        else Machine.Stop.returned false (slots at_ target)), m) := by
  rcases d with ⟨⟨decl, code⟩, unwind, occupied⟩
  change code = body at h
  subst code
  by_cases first : at_ ≤ target <;> by_cases second : (8 : UInt64) ≤ target-at_ <;>
    simp [Machine.exec, Machine.advance, body, runOp, slots, readArg, liveAt, Vive.Core.IR.Cmp.eval, Vive.Core.IR.Bin.eval,
      first, second, bind, Except.bind, pure, Except.pure]

/-- The machine's guards succeed exactly when the target is in the payload,
and adding the published position to its start recovers the target. -/
theorem admitted_iff (at_ target : UInt64) :
    at_ ≤ target ∧ (8 : UInt64) ≤ target-at_ ↔ at_.toNat + 8 ≤ target.toNat := by
  constructor
  · rintro ⟨first, second⟩
    have h := UInt64.le_iff_toNat_le.mp second
    rw [UInt64.toNat_sub_of_le target at_ first] at h
    change 8 ≤ target.toNat - at_.toNat at h
    omega
  · intro h
    have first : at_ ≤ target := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨first, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le target at_ first]
    change 8 ≤ target.toNat - at_.toNat
    omega

theorem reconstruct (at_ target : UInt64) (inside : at_.toNat + 8 ≤ target.toNat) :
    at_.toNat + 8 + (target-at_-8).toNat = target.toNat := by
  obtain ⟨first, second⟩ := (admitted_iff at_ target).mpr inside
  rw [UInt64.toNat_sub_of_le _ _ second, UInt64.toNat_sub_of_le _ _ first]
  change at_.toNat + 8 + (target.toNat - at_.toNat - 8) = target.toNat
  omega

end Vive.Core.MatroskaPosition
