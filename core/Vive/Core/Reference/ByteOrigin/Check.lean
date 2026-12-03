-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Provider

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (Failure)

private def reason (q : CheckedProc) (row : Row) : Instr → String
  | .ret _ => "a returned byte descriptor has an unresolved argument origin"
  | .step op .. => match (uses op).find? (fun i => (roots row i).contains .unresolved) with
    | some i => s!"unresolved backing for byte descriptors in '{q.decl.slots[i]!.name}'"
    | none => "unresolved transfer of byte descriptors through this instruction"
  | _ => "unresolved transfer of byte descriptors on this edge"

def certify (p : Checked) : Except Failure (PLift (Plan p)) := do
  let loans ← OctetLifetime.certify p
  if proof : Covers p then return ⟨⟨proof,loans.down⟩⟩
  for q in p.procs do
    unless native p q do throw ⟨q.decl.name,none,"provider may stage a new byte descriptor"⟩
    unless q.decl.locals.all (literalMatches p) do throw ⟨q.decl.name,none,"literal extent does not match its region"⟩
    let t := analyze p q
    for pc in [:q.code.size] do
      let op := q.code[pc]!
      unless inspect p q t pc op do throw ⟨q.decl.name,some pc,reason q (here t pc) op⟩
  throw ⟨"",none,"unresolved byte origins at frame entry"⟩

end Vive.Core.Reference.ByteOrigin
