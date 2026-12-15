-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.Masked
import Vive.C.Views.Search.Distance

/-! The parsed memchr arm identifies the first matching
    unsigned byte, or the end if the word cannot fit in a
    byte. Its physical pointer difference is the byte distance. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}

open C.Views.Search

private theorem offset (n : Nat) (begin_ at_ : Nat) :
    Fast.skip.go a heap key begin_ at_ n =
      (Query.needle.scan key a heap (begin_+at_).toUInt64 n).map (at_+·) := by
  induction n generalizing at_ with
  | zero => simp [Query.scan,Fast.skip.go]
  | succ n ih =>
    rw [Query.scan,Fast.skip.go]
    cases seen : a.load? heap (begin_+at_).toUInt64 with
    | none => rfl
    | some b =>
      by_cases eq : b.toUInt64 = key
      · simp [eq,Query.permit]
      · simp [Query.permit,eq,ih,←UInt64.add_assoc]
        cases Query.needle.scan key a heap (UInt64.ofNat begin_ + UInt64.ofNat at_ + 1) n <;>
          simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem absent (large : key.toNat > 255) (live : Lanes.Readable a heap)
    (room : Lanes.Guarded i end_ a.len n) : Query.needle.scan key a heap i n = some n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have fit := room (by omega)
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (live _ (Lanes.bound fit (by omega)).2)
    have tail_ := ih (i:=i+1) (fun _ => Lanes.tail fit (k:=1) (by omega))
    rw [Query.scan,read]
    simp [Query.permit,Fast.no_byte large b,tail_]

theorem library (live : Lanes.Readable a heap) (room : Lanes.Guarded i end_ a.len count) :
    Fast.skip a heap key i.toNat count = Query.needle.scan key a heap i count := by
  unfold Fast.skip
  split
  · rename_i big
    exact (absent big live room).symm
  · rw [Fast.byte_key (by omega),offset]; simp

theorem first_match (live : Lanes.Readable a heap) (room : Lanes.Guarded i end_ a.len count) :
    ∃ n, Query.needle.scan key a heap i count = some n ∧ Fast.Distance a heap key i.toNat 0 count n := by
  obtain ⟨n,ok,_⟩ := complete (q:=.needle) (key:=key) True.intro live room
  exact ⟨n,ok,Fast.distance ((library live room).trans ok)⟩

/-- Subtraction from the search base gives the skipped count.
    From the view base (`i = 0`) it gives the cursor itself. -/
theorem pointer_delta (addr i n : UInt64) : (addr+(i+n))-(addr+i)=n := by
  rw [←UInt64.add_assoc,UInt64.add_comm (addr+i) n,UInt64.add_sub_cancel]

theorem find_eq (live : Lanes.Readable a heap) :
    Query.find q key a heap i (space i end_ a) = Query.scan q key a heap i (space i end_ a) := by
  cases q with
  | needle => exact library live guarded
  | masked _ _ => exact Masked.found false live guarded
  | while_ _ | repeated => rfl

end ViveProofs.Renderer.Views.Seeking
