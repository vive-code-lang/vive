-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Plan

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (Failure)

private def reason (q : CheckedProc) (live : List Nat) : Instr → String
  | .ret _ => s!"outstanding octet loans on ordinary return: {live.map fun i => q.decl.slots[i]!.name}"
  | .step (.lendOctets i s) .. | .step (.object (.lend i s ..)) .. => s!"unresolved lifetime of '{q.decl.slots[i]!.name}' materialized from '{q.decl.slots[s]!.name}'"
  | .step (.returnOctets i s _) .. | .step (.object (.restore s i ..)) .. => s!"unresolved restoration of '{q.decl.slots[s]!.name}' from '{q.decl.slots[i]!.name}'"
  | .step (.call name ..) .. => s!"unresolved descriptors or outstanding loans across call to '{name}'"
  | .step .joinStart .. => "unresolved descriptors or outstanding loans across worker transfer"
  | _ => "unresolved descriptor, parent or live set of a temporary octet loan"

def certify (p : Checked) : Except Failure (PLift (Covers p)) := do
  if plan : Covers p then return ⟨plan⟩
  for q in p.procs do
    let ids := table q
    if !(atSite ids 0).isEmpty then throw ⟨q.decl.name,some 0,"a loan return is reachable before its issuance"⟩
    if !publishes q then throw ⟨q.decl.name,none,"native publication may rebind an incoming descriptor"⟩
    for pc in [:q.code.size] do
      let ins := q.code[pc]!
      if !instruction p q ids pc ins then throw ⟨q.decl.name,some pc,reason q (atSite ids pc) ins⟩
  throw ⟨"",none,"unresolved lifetime of a temporary octet loan"⟩

end Vive.Core.Reference.OctetLifetime
