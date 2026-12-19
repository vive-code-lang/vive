-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Methods.Frame

namespace Vive.Core.Methods

private def loan : Option (LoanOrigin Nat) → String
  | none => "no loan"
  | some (.exact i _) => s!"a loan from slot {i+1}"
  | some (.product a b) => s!"a loan from slots {a+1} and {b+1}"
  | some (.alternatives a b rest) =>
    "a loan from any of slots " ++ String.intercalate ", " ((a :: b :: rest).map (fun i => toString (i+1)))

private def difference (want got : Formal) : String := Id.run do
  if want.ty != got.ty then return s!"has type {got.ty.spelling}, expected {want.ty.spelling}"
  for (side, left, right) in [("entry", want.entry, got.entry), ("success", want.yes, got.yes),
      ("refusal", want.no, got.no)] do
    if left != right then return s!"must be {if left then "live" else "vacant"} on {side}"
  if want.value != got.value then
    return if want.value then "requires a by-value input" else "cannot be passed by value"
  if want.origins != got.origins then return s!"has {loan got.origins}, expected {loan want.origins}"
  return "has a different frame field identity"

private def explain (expected : Proc) (bindings : List (String × Ty)) (target : Proc) : String := Id.run do
  if expected.args.length != target.args.length then
    return s!"expected {expected.args.length} slots, got {target.args.length}"
  for ((want, got), i) in ((formals expected bindings).zip (formals target [])).zipIdx do
    if want != got then
      let slot := target.args[i]!
      let name := (slot.binding.map FormalBinding.name).getD slot.name
      let name := (target.sourceSlots.lookup name).getD name
      return s!"slot {i+1} '{name}' {difference want got}"
  let side := if expected.capabilities.entry != target.capabilities.entry then "entry"
    else if expected.capabilities.yes != target.capabilities.yes then "success" else "refusal"
  return s!"capability grants differ on {side}"

def methodName (d : Proc) : String :=
  match d.interfaceMember with
  | some m => m.protocol ++ "." ++ m.name
  | none => d.sourceName

/-- Explain a failed comparison using the substituted types and positional
    loan origins that the checker compared. -/
def frameMismatch (expected : Proc) (bindings : List (String × Ty)) (target : Proc) : String :=
  s!"'{target.sourceName}' does not match the types and modes of '{methodName expected}' ({explain expected bindings target})"

end Vive.Core.Methods
