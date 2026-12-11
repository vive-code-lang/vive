import Vive.InputArity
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

def parseWordInput (word : String) : Result UInt64 := do
  let some n := word.toNat? | throw s!"expected an unsigned decimal word, got '{word}'"
  unless n < 2 ^ 64 do throw s!"word out of range: '{word}'"
  return n.toUInt64

def parseIntInput (t : Ty) (text : String) : Result UInt64 := do
  if t == .word then return ← parseWordInput text
  let some d := t.intDomain? | throw "entry requires integer arguments"
  let some n := decimalInt? text | throw s!"expected a decimal {t.spelling}, got '{text}'"
  unless d.contains n do throw s!"'{text}' is outside {t.spelling}"
  return intWord n

def runEntry (p : Checked) (flags : List String) : Result String := do
  let (positionals, limits) ← splitRunArgs flags
  let (name, words) := match positionals with
    | [] => ("main", [])
    | proc :: inputs => (proc, inputs)
  let proc := (← p.entry name).decl
  let output ← proc.hostEntryResult
  let some d := proc.args[output]!.ty.intDomain? | throw "expected an integer result"
  let live := proc.args.filter (·.live)
  unless live.length == words.length do throw (inputArityError name (live.map (·.name)) words.length)
  let inputs ← (live.zip words).mapM fun (s,n) => HostInput.word <$> parseIntInput s.ty n
  let policy : RunPolicy := {
    maxElements := (limits.lookup "--max-elements").getD ({} : RunPolicy).maxElements,
    denyAttempt := limits.lookup "--deny-allocation" }
  let (report,_) ← runHostObserved p name inputs ((limits.lookup "--fuel").getD 100000) policy
  let (ok,word) ← report.returned
  if ok then
    return "{\"status\":\"ok\",\"result\":" ++ toString (d.rep.decode word.get!) ++ "}"
  return "{\"status\":\"err\",\"result\":null}"

def checkMain (p : Checked) : Result Unit := do
  let some entry := p.procs.find? (·.decl.name == "main") | throw "expected a main procedure"
  if entry.decl.args.any (·.live) then throw "executable main must take no input"
  discard <| entry.decl.wordEntryResult

end Vive.Core.Reference
