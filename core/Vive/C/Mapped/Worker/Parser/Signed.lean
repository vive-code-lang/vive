-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Parser
import Vive.C.Mapped.Worker.Parser.Blocks
import Vive.C.Destructors

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

private def drop (vs : Vars) (ts : Tokens) : Option ((Nat × String) × Tokens) := do
  let (call,ts) ← Destructors.call ts
  guard (call.arg.pointer && vs.all (·.name != call.target))
  return ((← vs.id? call.arg.place,call.target),ts)

private def negative (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  let (drops,.name "return" :: .symbol "-" :: .number 1 :: .symbol ";" :: rest) :=
    Scalar.TokenReader.many (drop vs) ts | none
  return (.negative drops,rest)

private def signedBlock (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (site,bad,rest) := Scalar.Parser.signedInvocationWith Scalar.Parser.actual
      (fun n => vs.any (·.name == n)) ts then
    return (← invoke vs site (some bad),rest)
  negative vs ts <|> block vs ts

/-- A fault jumps to shared cleanup. Read both labels from the
    signed worker, counting the jump and its return as one step. -/
def signedEntries (vs : Vars) (ts : Tokens) : Option (Vars × List (String × Block)) := do
  let blocks ← Scalar.Parser.labelledBlocks (signedBlock vs) ts true
  let exits := blocks.filter (fun (_,b) => b matches .negative ..)
  return ([],blocks.map fun (label,b) =>
    let next := match b with
      | .jump dst => (exits.lookup dst).getD b
      | _ => b
    (label,next))

end Vive.C.Mapped.Body.Parser
