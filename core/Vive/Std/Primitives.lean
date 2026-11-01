import Vive.Std.Model
import Vive.Frontend.Model

/-! Lower the operations and frame syntax of the linked standard libraries to
the same typed instruction vocabulary used by the checker and interpreter. -/
namespace Vive.Std.Primitives

open Vive.Frontend
open Vive.Standard (Ctx Op Cut)

private def splitRights (imports : List Library) (words : List String) : Result (List String × Channel.Rights) := do
  let (ends, slots) := words.partition (·.startsWith "@")
  for name in ends do
    unless name == "@tx" || name == "@rx" do throw s!"unknown channel endpoint '{name}'"
  unless ends.isEmpty do Library.channel.requireImport imports
  unless ends.Nodup do throw "a channel endpoint is named twice"
  if slots.contains "-" && slots != ["-"] then throw "'-' cannot be mixed with slot names"
  return (if slots == ["-"] then [] else slots, ⟨ends.contains "@tx", ends.contains "@rx"⟩)

private def channelSignature (imports : List Library) (names : SignatureNames) : Result (Signature LinkProgram.Ctx) := do
  let (args, entry) ← splitRights imports names.entry
  let (yes, success) ← splitRights imports names.success
  let (no, failure) ← splitRights imports names.failure
  let sig ← systemSignature ⟨args,yes,no⟩
  return ⟨sig.locals, (sig.entry,entry), ((sig.exits.1,success),(sig.exits.2,failure))⟩

private def channelCut (imports : List Library) (locals words : List String) : Result LinkProgram.Cut := do
  let (slots, ends) ← splitRights imports words
  return (← systemCut locals (if slots.isEmpty then ["-"] else slots), ends)

private def markers (imports : List Library) (words : List String) : Result (List String × Option String × Option String) := do
  let extract := fun (lib : Library) marker (ws : List String) => do
    let (marked,rest) := ws.partition (·.startsWith marker)
    match marked with
    | [] => pure (rest, none)
    | [one] => lib.requireImport imports; pure (rest, some (one.drop marker.length))
    | _ => throw s!"duplicate '{marker}' capability"
  let (ws,pub) ← extract .publication "@pub:" words
  let (rest,txn) ← extract .transaction "@txn:" ws
  return (if rest.isEmpty then ["-"] else rest, pub, txn)

private def named (category : String) (cases : List (String × α)) (s : String) : Result α :=
  (cases.lookup s).elim (.error s!"unknown {category} '{s}'") .ok

private def signaturePart (imports : List Library) (words : List String) := do
  let (rest, a, p) ← markers imports words
  let a ← a.mapM <| named "publication state" [
    ("root",AtomicLibrary.Ty.root),("writer",.writer),("reader",.reader),("granted",.granted),("observed",.observed)]
  let p ← p.mapM <| named "transaction state" [
    ("fresh",ProtocolLibrary.Ty.live .fresh),("uncertain",.live .uncertain),("committed",.live .committed),
    ("abandoned",.live .abandoned),("empty",.empty),("settled",.settled)]
  return (rest,a,p)

private def signature (imports : List Library) (s : SignatureNames) : Result (Signature Ctx) := do
  let (inputs,a,p) ← signaturePart imports s.entry
  let (outputs,yesA,yesP) ← signaturePart imports s.success
  let (errors,noA,noP) ← signaturePart imports s.failure
  let base ← channelSignature imports ⟨inputs,outputs,errors⟩
  return ⟨base.locals,(base.entry,a,p),((base.exits.1,yesA,yesP),(base.exits.2,noA,noP))⟩

private def frameCut (choice : Option String) : Result (Frame.Cut Unit) :=
  named "capability cut" [("left",.left),("right",.right),("split",.inner ())] (choice.getD "left")

private def cut (imports : List Library) (locals words : List String) : Result Cut := do
  let (rest,a,p) ← markers imports words
  return (← channelCut imports locals rest, ← frameCut a, ← frameCut p)

private def channelPrimitive (locals words : List String) : Result LinkProgram.Op := do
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

private def libraryPrimitive (lib : Library) (locals words : List String) : Result Op := do
  match lib, words with
  | .channel, _ => return .inl (← channelPrimitive locals words)
  | .publication, ["publish", n] =>
    let some value := n.toNat? | throw "publication payload must be a natural literal"
    return .inr (.inl (.publish value))
  | .publication, ["acquire"] => return .inr (.inl .poll)
  | .publication, ["read"] => return .inr (.inl .read)
  | .transaction, ["poll-cancel"] => return .inr (.inr .poll)
  | .transaction, ["submit"] => return .inr (.inr (.invoke .submit))
  | .transaction, ["reconcile"] => return .inr (.inr (.invoke .reconcile))
  | .transaction, ["abandon"] => return .inr (.inr (.invoke .abandon))
  | .transaction, ["finish-applied"] => return .inr (.inr (.finish .applied))
  | .transaction, ["finish-unapplied"] => return .inr (.inr (.finish .unapplied))
  | _, _ => throw s!"unknown {lib.name} instruction or wrong operands: '{String.intercalate " " words}'"

/-- Resolve a source operation in its module scope and lower it to a linked instruction. -/
def lower (imports : List Library) (locals words : List String) : Result Op := do
  let name :: args := words | throw "expected an instruction"
  match name.splitOn "." with
  | [_] => return .inl (.system (← systemPrimitive locals words))
  | [ns, op] =>
    let lib ← Library.resolve ns
    lib.requireImport imports
    libraryPrimitive lib locals (op :: args)
  | _ => throw s!"invalid instruction name '{name}'"

/-- A compact call passes the callee's declared slot prefix and capabilities.
    Capabilities absent from its signature stay in the caller's frame. -/
private def callCut (entry : Ctx) : Cut :=
  ((entry.1.1.length, entry.1.2), if entry.2.1.isSome then .left else .right,
    if entry.2.2.isSome then .left else .right)

def resolver (imports : List Library) : Resolver Ctx Op Cut :=
  ⟨signature imports, lower imports, cut imports, callCut, (·.1.1)⟩

end Vive.Std.Primitives
