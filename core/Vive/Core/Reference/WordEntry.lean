import Vive.Core.Check
import Vive.Core.Reference.Host

namespace Vive.Core.Reference

def splitRunArgs (args : List String) : Result (List String × List (String × Nat)) :=
  let rec split (positionals : List String) (limits : List (String × Nat)) :
      List String → Result (List String × List (String × Nat))
    | [] => pure (positionals.reverse, limits)
    | arg :: rest => do
      if !arg.startsWith "--" then return ← split (arg :: positionals) limits rest
      unless ["--max-elements", "--fuel", "--deny-allocation"].contains arg do
        throw s!"unknown value run option '{arg}'"
      if (limits.lookup arg).isSome then throw s!"repeated value run option '{arg}'"
      let value :: rest := rest | throw s!"{arg}: expected a nonnegative decimal integer"
      let some n := value.toNat? | throw s!"{arg}: expected a nonnegative decimal integer, got '{value}'"
      split positionals ((arg,n) :: limits) rest
  split [] [] args

structure WordRequest where
  name : String
  inputs : List UInt64
  policy : RunPolicy
  fuel : Nat

def parseWordInput (word : String) : Result UInt64 := do
  let some n := word.toNat? | throw s!"expected an unsigned decimal word, got '{word}'"
  unless n < 2 ^ 64 do throw s!"word out of range: '{word}'"
  return n.toUInt64

def WordRequest.parse (flags : List String) : Result WordRequest := do
  let (positionals, limits) ← splitRunArgs flags
  let (name, words) := match positionals with
    | [] => ("main", [])
    | proc :: inputs => (proc, inputs)
  let inputs ← words.mapM parseWordInput
  let policy : RunPolicy := {
    maxElements := (limits.lookup "--max-elements").getD ({} : RunPolicy).maxElements,
    denyAttempt := limits.lookup "--deny-allocation" }
  return ⟨name, inputs, policy, (limits.lookup "--fuel").getD 100000⟩

def wordResult (ok : Bool) (word : Option UInt64) : Result String := do
  if ok then
    let some n := word | throw "successful word entry returned no result"
    return "{\"status\":\"ok\",\"result\":" ++ toString n ++ "}"
  return "{\"status\":\"err\",\"result\":null}"

def runEntry (p : Checked) (flags : List String) : Result String := do
  let request ← WordRequest.parse flags
  let report ← runWordsObserved p request.name request.inputs request.fuel request.policy
  let (ok,word) ← report.returned
  wordResult ok word

def checkMain (p : Checked) : Result Unit := do
  let some entry := p.procs.find? (·.decl.name == "main") | throw "expected a main procedure"
  if entry.decl.args.any (·.live) then throw "executable main must take no input"
  discard <| entry.decl.wordEntryResult

end Vive.Core.Reference
