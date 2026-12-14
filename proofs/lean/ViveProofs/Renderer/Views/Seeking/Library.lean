-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.Distance
import Vive.C.Views.Search.Distance

/-! The parsed memchr arm identifies the first matching
    unsigned byte, or the end if the word cannot fit in a
    byte. Its physical pointer difference is the byte distance. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}

open C.Views.Search

private theorem delta (a b : Nat) : (a+(b+1)).toUInt64 = (a+b).toUInt64+1 := by
  rw [←Nat.add_assoc]
  exact UInt64.ofNat_add _ _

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
      · simp only [bind,Option.bind,Query.permit]
        have neq : (b.toUInt64 == key) = false := by simp [eq]
        have different : (b.toUInt64 != key) = true := by simp [eq]
        simp only [neq,different,Bool.false_eq_true,↓reduceIte,ih,delta]
        cases Query.needle.scan key a heap ((begin_+at_).toUInt64+1) n <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem absent (large : key.toNat > 255) (live : Lanes.Readable a heap)
    (room : Lanes.Guarded i end_ a.len n) : Query.needle.scan key a heap i n = some n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have fit := room (by omega)
    obtain ⟨b,read⟩ := Option.isSome_iff_exists.mp (live _ (Lanes.bound fit (by omega)).2)
    have ne : b.toUInt64 ≠ key := by
      have := b.toNat_lt
      have eq := UInt8.toNat_toUInt64 b
      intro same
      rw [same] at eq
      omega
    have tail_ := ih (i:=i+1) (fun _ => Lanes.tail fit (k:=1) (by omega))
    rw [Query.scan,read]
    simp [Query.permit,ne,tail_]

theorem library (live : Lanes.Readable a heap) (room : Lanes.Guarded i end_ a.len count) :
    Fast.skip a heap key i.toNat count = Query.needle.scan key a heap i count := by
  unfold Fast.skip
  split
  · rename_i big
    exact (absent big live room).symm
  · rw [offset]; simp

theorem first_match (live : Lanes.Readable a heap) (room : Lanes.Guarded i end_ a.len count) :
    ∃ n, Query.needle.scan key a heap i count = some n ∧ Fast.Distance a heap key i.toNat 0 count n := by
  obtain ⟨n,ok,_⟩ := complete (q:=.needle) (key:=key) True.intro live room
  exact ⟨n,ok,Fast.distance ((library live room).trans ok)⟩

theorem pointer_delta (addr i n : UInt64) : (addr+(i+n))-(addr+i)=n := by
  rw [←UInt64.add_assoc,UInt64.add_comm (addr+i) n,UInt64.add_sub_cancel]

theorem find_eq (live : Lanes.Readable a heap) :
    Query.find q key a heap i (space i end_ a) = Query.scan q key a heap i (space i end_ a) := by
  cases q with
  | needle => exact library live guarded
  | while_ _ | repeated _ => rfl

end ViveProofs.Renderer.Views.Seeking
