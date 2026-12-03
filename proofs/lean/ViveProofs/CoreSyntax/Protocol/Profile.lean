-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Authority
import ViveProofs.CoreSyntax.Linked.PublicFields

/-! Physical headers distinguish capability markers from fields
    and groups. Linked workers carry the authority of all three
    boundaries of their prepared source signatures. -/
namespace ViveProofs.CoreSyntax
open Vive.Source (Field)
open Schemas.Groups (Fields)

theorem Header.Declared.markers (h : Header.Declared words p) : Protocol.Lexical p.frame :=
  Protocol.lexical (Linked.lexical_fields h)

theorem Resolved.Contract.authority (h : Contract resolve imports loc file name private_ s n p) :
    Protocol.Authority imports s p.capabilities := (Protocol.capabilities_iff s).mp h.grants

theorem Linked.Typed.authority (h : Typed v f d src p) : Protocol.Authority f.imports src.frame p.capabilities :=
  (Protocol.capabilities_iff _).mp h.signature.2.2.2.2.2

theorem Linked.Worker.authority (h : Worker v m d p) :
    Protocol.Authority h.input.imports h.source.frame p.capabilities := h.typed.authority

theorem Linked.AuthoredWorker.authority (w : AuthoredWorker ms v m d p) :
    Protocol.Authority w.input.imports w.original.frame p.capabilities :=
  w.prepared.markers.authority.mpr w.toWorker.authority

end ViveProofs.CoreSyntax
