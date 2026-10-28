import Vive.Values.Compaction
import Vive.Values.Reference.Operations

namespace Vive.Std.VectorTransfer
open Vive.Values Vive.Values.Reference

/-- The library's unsigned-add check accepts exactly the representable totals. -/
theorem additional_fits (len additional : UInt64) :
    len ≤ len + additional ↔ len.toNat + additional.toNat < 2^64 := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
  have a := len.toNat_lt
  have b := additional.toNat_lt
  change len.toNat < 18446744073709551616 at a
  change additional.toNat < 18446744073709551616 at b
  change len.toNat ≤ (len.toNat + additional.toNat) % 18446744073709551616 ↔
    len.toNat + additional.toNat < 18446744073709551616
  omega

/-- Each step appends one unread element to the reserved destination. Closing
    the exhausted cursor returns the original prefix of the source. -/
private def transfer (c : Compaction α) (dst : Array α) : Nat → Option (Array α × Array α)
  | 0 => c.close.map (fun src => (src, dst))
  | n + 1 => do
    let (item, advanced) ← c.next
    transfer advanced (dst.push item) n

theorem transfer_suffix (kept dst : Array α) (holes : Nat) (suffix : List α) :
    transfer ⟨kept, holes, suffix⟩ dst suffix.length =
      some (kept, (dst.toList ++ suffix).toArray) := by
  induction suffix generalizing dst holes with
  | nil => simp [transfer, Compaction.close, Compaction.finish, Compaction.contents]
  | cons x xs ih => simp [transfer, Compaction.next, ih, List.append_assoc]

theorem split_at (cells : Array α) (atIndex : Nat) :
    let c := Compaction.startAt cells atIndex
    transfer c #[] c.unread.length =
      some ((cells.toList.take atIndex).toArray, (cells.toList.drop atIndex).toArray) := by
  simpa [Compaction.startAt] using
    transfer_suffix (cells.toList.take atIndex).toArray (#[] : Array α) 0 (cells.toList.drop atIndex)

/-- On an actual Reference frame the reserved put consumes the output owner,
    appends that exact Value, retains capacity, and performs no memory event. -/
theorem put_reserved (cap : Nat) (dst : Array Value) (item : Value) (mem : Memory)
    (room : dst.size < cap) :
    runOp policy #[some (.buffer cap dst), some item] mem (.put 0 1) =
      .ok ⟨true, #[some (.buffer cap (dst.push item)), none], mem⟩ := by
  change (if dst.size ≥ cap then
    pure ⟨false, #[some (.buffer cap dst), some item], mem⟩ else
    pure ⟨true, #[some (.buffer cap (dst.push item)), none], mem⟩ : Result Effect) = _
  rw [if_neg (Nat.not_le.mpr room)]
  rfl

end Vive.Std.VectorTransfer
