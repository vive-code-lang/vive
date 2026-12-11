-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.TableScans.Execution
import Vive.Core.Optimize.TableScans

namespace Vive.Core.TableScans
open Reference Reference.Machine

theorem Accessor.exec_lookup (a : Accessor proc) (read : readArg slots (.reg 0) = .ok index)
    (stack : List Continuation) :
    exec program policy (fuel+2) ⟨proc,0,slots⟩ stack mem =
      let value := a.table.words[index.toNat]?
      let after := (value.map fun w => slots.set! 0 (some (.word w))).getD slots
      match stack with
      | [] => .ok (.returned value.isSome after,mem)
      | k :: rest =>
        exec program policy fuel
          ⟨k.caller.proc, (if value.isSome then k.yes else k.no),
            restoreArgs k.caller.slots k.args (restoreParents k.parents after)⟩ rest mem := by
  exact a.toLookup.exec_lookup read stack

theorem Plan.terminal_preserves (plan : Plan) (h : plan.terminal p observed = true) (visible : slot ∈ observed) :
    slot ∉ plan.written := by
  intro written
  simp [Plan.terminal,List.all_eq_true] at h
  have keeps := h.1 slot visible
  simp [List.contains_iff_mem,written] at keeps

/-- Byte-by-byte acceptance for the two suffixes at the current cursors. -/
def prefixMatches : List UInt8 → List UInt8 → Nat → Bool
  | _, _, 0 => true
  | x::xs, y::ys, n+1 => x == y && prefixMatches xs ys n
  | _, _, _+1 => false

theorem prefixMatches_iff (xs ys : List UInt8) (n : Nat) :
    prefixMatches xs ys n = true ↔ n ≤ xs.length ∧ n ≤ ys.length ∧ xs.take n = ys.take n := by
  induction n generalizing xs ys with
  | zero => simp [prefixMatches]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [prefixMatches,ih,Nat.succ_le_succ_iff]
    constructor
    · rintro ⟨a,b,c,d⟩; exact ⟨b,c,a,d⟩
    · rintro ⟨a,b,c,d⟩; exact ⟨c,a,b,d⟩

/-- The last loaded byte, and every earlier one, can be restored from the
    matched table range when the optimized branch reaches its original exit. -/
theorem matched_byte (matched : prefixMatches input table length = true) (inside : i < length) :
    input[i]? = table[i]? := by
  have same := ((prefixMatches_iff input table length).mp matched).2.2
  have point := congrArg (fun (xs : List UInt8) => xs[i]?) same
  simpa only [List.getElem?_take_of_lt inside] using point

/-- A complete slice lies inside the 64-bit host length. Its cursor advance
    agrees with ordinary word addition, including the final one-past position. -/
theorem advance_covered (cursor count : UInt64) (room : cursor.toNat + count.toNat ≤ length)
    (host : length < 2^64) : (cursor + count).toNat = cursor.toNat + count.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt room host

end Vive.Core.TableScans
