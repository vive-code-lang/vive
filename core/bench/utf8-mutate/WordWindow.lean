import Vive.Values.Run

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

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected window source and tape")
  let program ← IO.ofExcept (check (← readProgram source))
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let parse := fun s : String => IO.ofExcept (s.toNat?.elim (.error s!"invalid {s}") Except.ok)
    let logical::first::size::child::childSize::index::width::ok::word::bytes ← (line.splitOn " ").mapM parse
      | throw (IO.userError "incomplete byte window")
    let raw := ByteArray.mk (bytes.map Nat.toUInt8).toArray
    let params := [logical,first,size,child,childSize,index,width].map (HostInput.word ∘ Nat.toUInt64)
    let (result,_) ← IO.ofExcept (runHostObserved program "projected" (.bytes raw :: params) 15000 {})
    unless result.fault.isNone && result.ok == (ok == 1) &&
        result.word == (if ok == 1 then some word.toUInt64 else none) &&
        result.allocationsAttempted == 1 && result.elementsHeld == 0 &&
        result.ownersCreated == result.ownersReleased.size do
      throw (IO.userError s!"window mismatch {line}: {repr result}")
    count := count + 1
  IO.println s!"{count} checked packed byte windows"
