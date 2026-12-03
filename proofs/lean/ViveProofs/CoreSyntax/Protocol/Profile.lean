-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Protocol.Authority
import ViveProofs.CoreSyntax.Linked.PublicFields

/-! Physical headers distinguish capability markers from fields
    and groups. Linked workers carry the authority of all three
    boundaries of their prepared source signatures. -/
namespace ViveProofs.CoreSyntax
open Vive.Source (Field)
open Schemas.Groups (Fields)

theorem Protocol.lexical (src : Fields s) : Lexical s := by
  intro f mem
  have good := src _ mem
  cases f with
  | capability w => exact ⟨fun _ => ⟨w,rfl⟩,fun _ => marker.mpr good⟩
  | group w =>
    have m : w.toList.head? = some '%' := good
    simp only [Field.entryToken,marker,m]
    simp
  | slot x =>
    have some_ := (Schemas.Groups.individual x good.1).2
    have not_ : ¬ (Field.slot x).entryToken.startsWith "@" := by
      intro bad
      have no := (Schemas.Groups.capability (marker.mp bad)).2
      rw [some_] at no
      cases no
    simp [not_]

theorem Header.Declared.markers (h : Header.Declared words p) : Protocol.Lexical p.frame :=
  Protocol.lexical (Linked.lexical_fields h)

theorem Resolved.Contract.authority (h : Contract resolve imports loc file name private_ s n p) :
    Protocol.Authority imports s p.capabilities := (Protocol.capabilities_iff s).mp h.grants

theorem Linked.Typed.authority (h : Typed v f d src p) : Protocol.Authority f.imports src.frame p.capabilities :=
  (Protocol.capabilities_iff _).mp h.signature.2.2.2.2.2

theorem Linked.Worker.authority (h : Worker v m d p) :
    Protocol.Authority h.input.imports h.source.frame p.capabilities := h.typed.authority

end ViveProofs.CoreSyntax

