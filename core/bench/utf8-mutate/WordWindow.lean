import Vive.Values.Run
import Std.Tactic.BVDecide

open Vive.Values

/-- A read of a child stays inside the logical byte extent and its initialized words. -/
theorem window_read_extent (logical initialized first size child childSize index width : Nat)
    (backing : (logical + 7) / 8 ≤ initialized)
    (parent : first + size ≤ logical) (nested : child + childSize ≤ size)
    (read : index + width ≤ childSize) :
    first + child + index + width ≤ logical ∧ logical ≤ 8 * initialized := by omega

/-- A straddling nonempty read touches a second initialized word. -/
theorem window_second_word (absolute width initialized : Nat) (fits : absolute + width ≤ 8 * initialized)
    (straddles : 8 - absolute % 8 < width) :
    absolute / 8 + 1 < initialized := by omega

private def equalLanes (word : BitVec 64) (byte : BitVec 8) : BitVec 64 :=
  let bits := word ^^^ (byte.setWidth 64 * 0x0101010101010101)
  let low := (bits &&& 0x7f7f7f7f7f7f7f7f) + 0x7f7f7f7f7f7f7f7f
  ~~~(low ||| bits ||| 0x7f7f7f7f7f7f7f7f)

/-- Each set bit marks an actual matching byte, even beside a zero or one
    byte. The same mask therefore locates the first and last matching lanes. -/
theorem window_equal_lane (word : BitVec 64) (wanted : BitVec 8) (k : Nat) (in_range : k < 8) :
    (equalLanes word wanted).extractLsb' (8*k+7) 1 = 1 ↔
      word.extractLsb' (8*k) 8 = wanted := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst k <;> unfold equalLanes <;> bv_decide

/-- Intersecting the masks of neighboring reads keeps exactly the starts
    whose two bytes both match. -/
theorem window_equal_pair_lane (left right : BitVec 64) (a b : BitVec 8) (k : Nat) (in_range : k < 8) :
    ((equalLanes left a) &&& (equalLanes right b)).extractLsb' (8*k+7) 1 = 1 ↔
      left.extractLsb' (8*k) 8 = a ∧ right.extractLsb' (8*k) 8 = b := by
  rw [← window_equal_lane left a k in_range, ← window_equal_lane right b k in_range]
  generalize equalLanes left a = x
  generalize equalLanes right b = y
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst k <;> bv_decide

def main (args : List String) : IO Unit := do
  let [source, tape, entry] := args | throw (IO.userError "expected window source, tape and entry")
  let program ← IO.ofExcept (check (← readProgram source))
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let parse := fun s : String => IO.ofExcept (s.toNat?.elim (.error s!"invalid {s}") Except.ok)
    let logical::first::size::child::childSize::index::width::ok::word::bytes ← (line.splitOn " ").mapM parse
      | throw (IO.userError "incomplete byte window")
    let raw := ByteArray.mk (bytes.map Nat.toUInt8).toArray
    let params := [logical,first,size,child,childSize,index,width].map (HostInput.word ∘ Nat.toUInt64)
    let (result,_) ← IO.ofExcept (runHostObserved program entry (.bytes raw :: params) 40000 {})
    unless result.fault.isNone && result.ok == (ok == 1) &&
        result.word == (if ok == 1 then some word.toUInt64 else none) &&
        result.allocationsAttempted == 1 && result.elementsHeld == 0 &&
        result.ownersCreated == result.ownersReleased.size do
      throw (IO.userError s!"window mismatch {line}: {repr result}")
    count := count + 1
  IO.println s!"{count} checked packed byte windows"
