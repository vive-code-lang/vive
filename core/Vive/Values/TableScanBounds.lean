import Vive.Values.Optimize.TableScans
import Vive.Values.Reference.Machine

namespace Vive.Values.TableScans
open Reference Reference.Machine

/-- A qualified literal accessor executes its checked lookup and returns in two
    machine steps. The original continuation receives the unchanged memory and
    the original word on refusal, or the selected table word on success. -/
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
  cases found : a.table.words[index.toNat]? with
  | none =>
    cases stack <;>
      simp [exec,advance,a.load,a.miss,runOp,read,found,bind,pure,Except.bind,Except.pure]
  | some w =>
    cases stack <;>
      simp [exec,advance,a.load,a.hit,runOp,read,found,bind,pure,Except.bind,Except.pure]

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

end Vive.Values.TableScans
