-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Plan
import Vive.Certification
import Vive.Certification.Traversal

namespace Vive.Core.Reference.OctetLifetime

private def reason (q : CheckedProc) (live : List Nat) : Instr → String
  | .ret _ => s!"outstanding octet loans on ordinary return: {live.map fun i => q.decl.slots[i]!.name}"
  | .step (.lendOctets i s) .. | .step (.object (.lend i s ..)) .. => s!"unresolved lifetime of '{q.decl.slots[i]!.name}' materialized from '{q.decl.slots[s]!.name}'"
  | .step (.returnOctets i s _) .. | .step (.object (.restore s i ..)) .. => s!"unresolved restoration of '{q.decl.slots[s]!.name}' from '{q.decl.slots[i]!.name}'"
  | .step (.call name ..) .. => s!"unresolved descriptors or outstanding loans across call to '{name}'"
  | .step .joinStart .. => "unresolved descriptors or outstanding loans across worker transfer"
  | _ => "unresolved descriptor, parent or live set of a temporary octet loan"

private def checkBody (p : Checked) (q : CheckedProc) : Certification.Result (PLift (Body p q)) := do
  let ids := table q
  if entry : atSite ids 0 = [] then
    if published : Interleaving.Schedule.publishes q then
      let sites ← Certification.indices (P := fun pc : Fin q.code.size => instruction p q ids pc q.code[pc]) fun pc => do
        let ins := q.code[pc]
        if ok : instruction p q ids pc ins then return ⟨ok⟩
        throw ⟨q.decl.name,some pc,reason q (atSite ids pc) ins⟩
      return ⟨entry,published,sites.down⟩
    throw ⟨q.decl.name,none,"native publication may rebind an incoming descriptor"⟩
  throw ⟨q.decl.name,some 0,"a loan return is reachable before its issuance"⟩

def certify (p : Checked) : Certification.Result (PLift (Covers p)) :=
  Certification.all (checkBody p) p.procs

end Vive.Core.Reference.OctetLifetime
