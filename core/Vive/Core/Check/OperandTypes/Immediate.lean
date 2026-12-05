-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Copies
import Vive.Core.Typing.Allocation.Shape

/-! A primitive's structural permissions are already checked when its
    operands are resolved. A call uses its linked type bounds; clearing
    and disposal additionally depend on the live source frame. -/
namespace Vive.Core.Check.OperandScope
open Typing
open Requirements (Valid)

def Immediate (g : Env) : Op → Prop
  | .scalar i (.copy _) | .scalar i (.project ..) | .object (.fill _ i _) => Valid g.records .copy (g.ty i)
  | .equalViews _ a _ => (g.ty a).isByteView ∨ (g.ty a).isIntegerSlice
  | .hash _ a | .equal a _ | .compareKeys _ a _ => Valid g.records .key (g.ty a)
  | .hashRef _ a | .relateRefs .equal _ a _ => Valid g.records .key (g.ty a).referent
  | .relateRefs .compare _ a _ => Valid g.records .order (g.ty a).referent
  | .copyWithin dst .. | .copyFromSlice dst .. => ∃ t, g.ty dst = .buf t ∧ Valid g.records .copy t ∧ Valid g.records .forget t
  | .extendWithin dst .. | .appendSlice dst .. => ∃ t, g.ty dst = .buf t ∧ Valid g.records .copy t
  | _ => True

theorem Immediate.copies (yes : Immediate g op) : Copies g op := by
  unfold Copies
  split <;> first | exact yes | trivial

def delayed : Op → Bool
  | .call .. | .clear _ | .drop _ => true
  | _ => false

private theorem compared (yes : Immediate g (.equalViews dst a b))
    (req : k ∈ usedBy g (.equalViews dst a b)) : Valid g.records k.1 k.2 := by
  simp only [usedBy] at req
  split at req <;> try contradiction
  rename_i t hit
  cases List.mem_singleton.mp req
  simp only [Immediate,hit,Ty.isByteView,Ty.isIntegerSlice] at yes
  cases t <;> first | rfl | simp [Ty.intDomain?] at yes

theorem Immediate.used (yes : Immediate g op) (local_ : delayed op = false) (req : k ∈ usedBy g op) :
    Valid g.records k.1 k.2 := by
  unfold usedBy at req
  split at req <;> try contradiction
  all_goals first
    | (cases List.mem_singleton.mp req; exact yes)
    | exact compared yes req
    | (obtain ⟨t,ty,accepted⟩ := yes
       simp only [ty,List.mem_cons,List.not_mem_nil,or_false] at req
       first | (cases req; exact accepted) | (rcases req with rfl | rfl <;> first | exact accepted.1 | exact accepted.2))

theorem Immediate.remap {r : ReadMap} (yes : Immediate g op) (ty : r.Typed g.slots) : Immediate g (r.operation op) := by
  cases op <;> try exact yes
  case' scalar _ expr => cases expr <;> exact yes
  case' relateRefs relation _ _ _ => cases relation
  case' object op | host op | protocol op | bank op | destination op => cases op <;> try exact yes
  all_goals simpa only [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,
    pure_bind,Immediate,Typing.Allocation.view ty.places] using yes

theorem immediate_place (valid : Valid g.records .copy (g.ty dst)) : Immediate g (Op.readPlace dst src t path) := by
  unfold Op.readPlace
  split
  · exact valid
  split <;> first | trivial | exact valid

theorem bulk (found : Requirements.bulkUses op = some (dst,ks)) (ty : g.ty dst = .buf t)
    (copy : Requirements.Property.duplicate ∈ ks → Valid g.records .copy t)
    (forget : Requirements.Property.forget ∈ ks → Valid g.records .forget t) : Immediate g op := by
  unfold Requirements.bulkUses at found
  split at found <;> try contradiction
  all_goals cases found
  all_goals first
    | exact ⟨t,ty,copy List.mem_cons_self,forget (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | exact ⟨t,ty,copy List.mem_cons_self⟩

end Vive.Core.Check.OperandScope
