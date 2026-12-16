-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
import Vive.Source.Syntax
import Vive.Source.Signature.Labels

namespace Vive.Surface.Export
open Source

private def bare (n : String) := if n.endsWith "?" then n.dropRight 1 else n

private def slotName (spelling : String) := bare (Text.before spelling ':')

def slotNames (frame : Signature) (locals : List String) :=
  frame.inputRoots ++ frame.formals.map Formal.name ++ locals.map slotName

/-- Gather the initial unlabelled local declarations in source order. -/
def leadingLocals (body : Array Line) (i : Nat) (names : List String) : List String × Nat :=
  if h : i < body.size then
    match Source.statement body[i].words with
    | (none,"locals" :: xs) =>
      let names := (sharedTypes (xs.filter (· != "-"))).reverseAux names
      leadingLocals body (i+1) names
    | _ => (names.reverse,i)
  else (names.reverse,i)
termination_by body.size-i

end Vive.Surface.Export
