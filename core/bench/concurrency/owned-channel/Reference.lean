import Vive.Frontend
import Vive.Core.Check
import Vive.Core.Run

open Vive.Core

/-- Choose dispatch refusal at a particular checked procedure, then step the same reference
    machine used by the ordinary runner. The worker execution order is left then right. -/
private def scheduled (p : Checked) (refuse : Option String) :
    Nat → Reference.Machine.Frame → List Reference.Machine.Continuation → Reference.Memory →
      Result (Reference.Machine.Stop × Reference.Memory)
  | 0, _, _, _ => throw "nested schedule exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    let policy : RunPolicy := {admitParallel := refuse != some f.proc.decl.name}
    match ← Reference.Machine.advance p policy f stack mem with
    | .stop result final => return (result, final)
    | .next next rest after => scheduled p refuse fuel next rest after

private def checkNested (file : String) : IO Nat := do
  let parsed ← ((·.program) <$> Vive.Frontend.load file)
  let checked ← IO.ofExcept <| check parsed
  let p ← IO.ofExcept <| lowerKeys checked "nested"
  let root ← IO.ofExcept <| Reference.Machine.findProc p "nested"
  let [pc] := Parallel.gates root | throw <| IO.userError "expected one outer dispatch"
  let gate ← IO.ofExcept <| Parallel.site root pc
  let mut seen := 0
  for refuse in [none, some root.decl.name, some gate.left.name] do
    for l in ([0,1] : List UInt64) do
      for r in ([0,1] : List UInt64) do
        let slots : Reference.Slots := #[some (.word l), some (.word r), some (.word 713), none]
        let (result, mem) ← IO.ofExcept <| scheduled p refuse 120 (Reference.Machine.frame root slots) [] {}
        let .returned true out := result | throw <| IO.userError "nested root refused"
        let answer ← IO.ofExcept <| Reference.readArg out (.reg 3)
        let expect := if refuse == some root.decl.name then 5 else if refuse == some gate.left.name then 4
                      else (if l == 0 then 2 else 0) + (if r == 0 then 1 else 0)
        unless answer == expect && mem.held == 0 && mem.attempts == (if refuse == some root.decl.name then 0 else 2) do
          throw <| IO.userError s!"wrong nested outcome {refuse} {l} {r}: {answer}/{mem.held}/{mem.attempts}"
        seen := seen + 1
  return seen

def main (args : List String) : IO Unit := do
  let [source, nested] := args | throw <| IO.userError "expected outcomes.vive and nested.vive"
  let program ← ((·.program) <$> Vive.Frontend.load source)
  let p ← IO.ofExcept <| check program
  let root ← IO.ofExcept <| prepareHostEntry p "outcomes"
  let mut seen := 0
  for launch in [false, true] do
    for l in ([0,1] : List UInt64) do
      for r in ([0,1] : List UInt64) do
        for denial in ([none, some 0, some 1] : List (Option Nat)) do
          let (report,_) ← IO.ofExcept <| root.runObserved [.word l, .word r] 100
            { admitParallel := launch, denyAttempt := denial }
          let code : UInt64 := if !launch then 4 else (if l == 0 then 2 else 0) + (if r == 0 then 1 else 0)
          let word := if denial.isSome then none else some code
          unless report.ok == denial.isNone && report.word == word && report.elementsHeld == 0 && report.fault.isNone do
            throw <| IO.userError s!"wrong outcome {launch} {l} {r} {denial}: {repr report}"
          seen := seen + 1
  let nestedCases ← checkNested nested
  IO.println s!"{seen} reference outcomes and {nestedCases} independent nested dispatch schedules"
