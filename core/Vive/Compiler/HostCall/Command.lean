-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall.Typed
import Vive.JsonOutput.Document

namespace Vive.Compiler.HostCall
open Core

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

structure RunArgs where
  positionals : List String
  fuel : Nat
  policy : RunPolicy

def parseRunArgs (flags : List String) : Result RunArgs := do
  let (positionals, limits) ← splitRunArgs flags
  let policy : RunPolicy := {
    maxElements := (limits.lookup "--max-elements").getD ({} : RunPolicy).maxElements,
    denyAttempt := limits.lookup "--deny-allocation" }
  return ⟨positionals, (limits.lookup "--fuel").getD 100000, policy⟩

/-- Run a positional host call with the supplied Reference limits. -/
def runEntry (p : Checked) (flags : List String) (resolve : String → Result String)
    (names : String → Option String := fun _ => none)
    (select := fun p n => lowerKeys p n) : Result String := do
  let args ← parseRunArgs flags
  let (name, inputs) := match args.positionals with
    | [] => ("main", [])
    | proc :: inputs => (proc, inputs)
  let name ← resolve name
  let entry ← prepareTyped p name select
  let bound ← bindPositional entry inputs names
  return JsonOutput.document (← runTyped entry bound args.fuel args.policy (positional := true))

end Vive.Compiler.HostCall
