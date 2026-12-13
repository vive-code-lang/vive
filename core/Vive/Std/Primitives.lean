import Vive.Std.GrantSyntax
import Vive.Std.Operations
import Vive.Frontend.Bank

/-! Lower the operations and frame syntax of the linked standard libraries to
the same typed instruction vocabulary used by the checker and interpreter. -/
namespace Vive.Std.Primitives

open Vive.Frontend

/-- The slot and nullary commands in the checked protocol grammar. -/
def slotCommands := ["channel.send","channel.recv","channel.try-send","channel.try-recv"]

def commands := ["channel.close-tx","channel.close-rx","channel.peer-closed",
  "publication.acquire","publication.read","transaction.poll-cancel","transaction.submit",
  "transaction.reconcile","transaction.abandon","transaction.finish-applied","transaction.finish-unapplied"]

def verbs := "publication.publish" :: slotCommands ++ commands

def channelPrimitive (locals words : List String) : Result Operation := do
  let slot := fun name => nameIndex "slot" name locals
  match words with
  | ["send", name] => return .sendWord true (← slot name)
  | ["recv", name] => return .recvWord true (← slot name)
  | ["try-send", name] => return .sendWord false (← slot name)
  | ["try-recv", name] => return .recvWord false (← slot name)
  | ["close-tx"] => return .channel (.close .tx)
  | ["close-rx"] => return .channel (.close .rx)
  | ["peer-closed"] => return .channel .wasClosed
  | _ => throw s!"unknown channel instruction or wrong operands: '{String.intercalate " " words}'"

def libraryPrimitive (lib : Library) (locals words : List String) : Result Operation := do
  match lib, words with
  | .channel, _ => return ← channelPrimitive locals words
  | .publication, ["publish", n] =>
    let some value := n.toNat? | throw "publication payload must be a natural literal"
    return .publication (.publish value)
  | .publication, ["acquire"] => return .publication .poll
  | .publication, ["read"] => return .publication .read
  | .transaction, ["poll-cancel"] => return .transaction .poll
  | .transaction, ["submit"] => return .transaction (.invoke .submit)
  | .transaction, ["reconcile"] => return .transaction (.invoke .reconcile)
  | .transaction, ["abandon"] => return .transaction (.invoke .abandon)
  | .transaction, ["finish-applied"] => return .transaction (.finish .applied)
  | .transaction, ["finish-unapplied"] => return .transaction (.finish .unapplied)
  | _, _ => throw s!"unknown {lib.name} instruction or wrong operands: '{String.intercalate " " words}'"

/-- Resolve a source operation in its module scope and lower it to a linked instruction. -/
def lower (imports : List Library) (locals words : List String) : Result Operation := do
  let name :: args := words | throw "expected an instruction"
  match name.splitOn "." with
  | [ns, op] =>
    let lib ← Library.resolve ns
    lib.requireImport imports
    libraryPrimitive lib locals (op :: args)
  | _ => throw s!"invalid instruction name '{name}'"

end Vive.Std.Primitives
