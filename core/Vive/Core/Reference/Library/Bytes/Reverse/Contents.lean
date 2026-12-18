-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.CopyBytes.Fields

/-! The two ends have been reversed after each swap. The unvisited
    middle still contains the original bytes. -/
namespace Vive.Core.Reference.Library.Bytes.Reverse
open Interleaving (valid)

def mirror (v : ByteView) (i : Nat) := v.length - i - 1

def content (v : ByteView) (m : Memory) (i : Nat) := byte m v (mirror v i)

theorem twice (inside : i < v.length) : mirror v (mirror v i) = i := by unfold mirror; omega

private def expected (v : ByteView) (m : Memory) (i j : Nat) :=
  if j < i ∨ mirror v j < i then content v m j else byte m v j

abbrev Stage (v : ByteView) (m n : Memory) (i : Nat) := Edited v m n (expected v m i)

theorem Stage.start : Stage v m m 0 := (Edited.same v m).agrees (by simp [expected])

theorem Stage.finish (s : Stage v m n i) (done : v.length-i ≤ i+1) : Edited v m n (content v m) := by
  refine s.agrees (fun j hj => ?_)
  unfold expected
  split
  · rfl
  · have mid : mirror v j=j := by unfold mirror at *;omega
    simp [content,mid]

theorem Stage.middle (s : Stage v m n i) (inside : i < v.length) (same : mirror v i=i) :
    Stage v m n (i+1) := by
  have f := s.finish (by unfold mirror at same;omega)
  refine f.agrees (fun j hj => ?_)
  unfold expected
  rw [if_pos (show j < i+1 ∨ mirror v j < i+1 by unfold mirror at *; omega)]

inductive Chunk where | byte | pair | word

def width : Chunk → Nat | .byte => 1 | .pair => 2 | .word => 8
def layout (chunk : Chunk) (right : Bool) : ByteLayout :=
  match chunk with
  | .byte => .u8
  | .pair => if right then .u16be else .u16le
  | .word => if right then .u64be else .u64le

theorem extent (chunk : Chunk) (side : Bool) : (layout chunk side).bytes = width chunk := by
  cases chunk <;> cases side <;> rfl

private theorem reflected (v : ByteView) (m : Memory) (chunk : Chunk) (side : Bool) (i j : Nat) (h : j < width chunk) :
    fieldByte (layout chunk (!side)) (v.wordAt m i (layout chunk side)) j =
      byte m v (i+(width chunk-1-j)) := by
  have flip : (layout chunk (!side)).shiftAt j = (layout chunk side).shiftAt (width chunk-1-j) := by
    cases chunk <;> cases side <;> simp [layout,width,ByteLayout.shiftAt,ByteLayout.bigEndian,ByteLayout.bytes] at * <;> omega
  have inside : width chunk-1-j < (layout chunk side).bytes := by rw [extent];omega
  simp only [fieldByte,flip,CopyBytes.lane_roundtrip _ _ _ _ _ inside,byte,Nat.add_assoc]

def right (v : ByteView) (chunk : Chunk) (i : Nat) := v.length-i-width chunk
def first (v : ByteView) (m : Memory) (chunk : Chunk) (i : Nat) :=
  RepeatedStores.writeField v m i (v.wordAt m (right v chunk i) (layout chunk true)) (layout chunk false)
def exchange (v : ByteView) (m : Memory) (chunk : Chunk) (i : Nat) :=
  RepeatedStores.writeField v (first v m chunk i) (right v chunk i) (v.wordAt m i (layout chunk false)) (layout chunk true)

/-- Both loads see the original middle. Where the stores overlap,
    either store therefore writes the same reflected byte. -/
theorem Stage.exchange (s : Stage v m n i) (backed : valid m v) (ext : v.external)
    (room : i+width chunk ≤ v.length-i) :
    Stage v m (Reverse.exchange v n chunk i) (i+width chunk) := by
  have pos : 0 < width chunk := by cases chunk <;> decide
  have a : i+(layout chunk false).bytes ≤ v.length := by rw [extent];omega
  have b : right v chunk i+(layout chunk true).bytes ≤ v.length := by rw [extent,right];omega
  apply ((s.field backed a ext _).field backed b ext _).agrees
  intro j h
  simp only [extent]
  have old (k : Nat) (inside : i ≤ k ∧ k < v.length-i) : byte n v k = byte m v k := by
    rw [s.atIndex k (by omega),expected,if_neg (by unfold mirror;omega)]
  by_cases r : right v chunk i ≤ j ∧ j < right v chunk i + width chunk
  · rw [if_pos r,expected,if_pos (by unfold right at r; unfold mirror;omega)]
    have got := reflected v n chunk false i (j-right v chunk i) (by omega)
    change fieldByte (layout chunk true) _ _ = _ at got
    rw [got,show i+(width chunk-1-(j-right v chunk i)) = mirror v j by unfold right mirror at *;omega,old]
    · rfl
    · unfold right mirror at *; omega
  by_cases l : i ≤ j ∧ j < i+width chunk
  · rw [if_neg r,if_pos l,expected,if_pos (by omega)]
    have got := reflected v n chunk true (right v chunk i) (j-i) (by omega)
    change fieldByte (layout chunk false) _ _ = _ at got
    rw [got,show right v chunk i+(width chunk-1-(j-i)) = mirror v j by unfold right mirror;omega,old]
    · rfl
    · unfold mirror; omega
  have same : (j < i+width chunk ∨ mirror v j < i+width chunk) ↔ (j < i ∨ mirror v j < i) := by
    unfold right mirror at *;omega
  simp only [if_neg r,if_neg l,expected,same]

/-- Reversing twice restores all selected bytes. Confinement also
    preserves every other byte and all non-byte memory state. -/
theorem involution (first : Edited v m n (content v m)) (second : Edited v n final (content v n)) :
    Edited v m final (byte m v) := by
  refine ⟨first.confined.trans second.confined,fun i hi => ?_⟩
  have room : mirror v i < v.length := by unfold mirror; omega
  rw [second.atIndex i hi,content,first.atIndex _ room,content,twice hi]

end Vive.Core.Reference.Library.Bytes.Reverse
