import Vive.Compiler.Load
import Vive.Core.Run
import Vive.Core.RangeReference

open Vive.Core

private theorem readsOnly {comparison : Result Bool} {write : Bool → Reference.Slots}
    (raw : (do
      let same ← comparison
      return ⟨true, write same, mem⟩ : Result Reference.Effect) = .ok out) :
    out.ok = true ∧ out.mem = mem := by
  cases comparison <;> cases raw
  exact ⟨rfl, rfl⟩

/-- A completed comparison preserves allocator memory and every slot other than
    its result, including both input descriptors and their owners. -/
theorem word_comparison_frame
    (raw : Reference.runOp policy slots mem (.equalViews dst a b) = .ok out) :
    (out.ok = true ∧ out.mem = mem) ∧
      ∀ i, i ≠ dst → out.slots[i]? = slots[i]? := by
  refine ⟨readsOnly raw, ?_⟩
  intro i other
  apply Range.reference_writes raw (changed := [dst]) rfl
  simpa using other

def main (args : List String) : IO Unit := do
  let [source, tape] := args | throw (IO.userError "expected word comparison source and tape")
  let worker ← IO.ofExcept (prepareHostEntry (← Vive.Compiler.load source) "word_equal")
  let mut count := 0
  for line in (← IO.FS.readFile tape).trim.splitOn "\n" do
    let [mode, a, n, b, m, denied, ok, attempts, wanted] ←
      (line.splitOn " ").mapM fun s => IO.ofExcept (s.toNat?.elim (.error s!"invalid {s}") Except.ok)
      | throw (IO.userError "incomplete comparison")
    let policy : RunPolicy := {denyAttempt := if denied == 18446744073709551615 then none else some denied}
    let inputs := [mode, a, n, b, m].map (HostInput.word ∘ Nat.toUInt64)
    let (result, _) ← IO.ofExcept (worker.runObserved inputs 10000 policy)
    unless result.fault.isNone && result.ok == (ok == 1) &&
        result.word == (if ok == 1 then some wanted.toUInt64 else none) &&
        result.allocationsAttempted == attempts && result.elementsHeld == 0 &&
        result.ownersCreated == result.ownersReleased.size do
      throw (IO.userError s!"word comparison mismatch {line}: {repr result}")
    count := count + 1
  IO.println s!"{count} checked word comparisons"
