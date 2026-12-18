-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Copies
import Vive.Core.Typing.Allocation.Shape
import Vive.Core.Typing.PermissionCases

/-! A primitive's structural permissions are already checked when its
    operands are resolved. A call uses its linked type bounds; clearing
    and disposal additionally depend on the live source frame. -/
namespace Vive.Core.Check.OperandScope
open Typing
open Requirements (Valid)

def Immediate (g : Env) : Op → Prop
  | .scalar i (.copy _) | .scalar i (.project ..) | .object (.fill _ i _) => Valid g.records .duplicate (g.ty i)
  | .equalViews _ a _ => (g.ty a).octetCarrier.isByteView ∨ (g.ty a).isIntegerSlice
  | .hash _ a | .equal a _ | .compareKeys _ a _ => Valid g.records .key (g.ty a)
  | .hashRef _ a | .relateRefs .equal _ a _ => Valid g.records .key (g.ty a).referent
  | .relateRefs .compare _ a _ => Valid g.records .order (g.ty a).referent
  | .copyWithin dst .. | .copyFromSlice dst .. | .fillRange dst (some _) .. => ∃ t, g.ty dst = .buf t ∧ Valid g.records .duplicate t ∧ Valid g.records .forget t
  | .extendWithin dst .. | .appendSlice dst .. | .fillRange dst none .. => ∃ t, g.ty dst = .buf t ∧ Valid g.records .duplicate t
  | _ => True

theorem Immediate.copies (yes : Immediate g op) : Copies g op := by
  cases op
  case scalar _ expr => cases expr <;> exact yes
  all_goals exact True.intro

def delayed : Op → Bool
  | .call .. | .clear _ | .drop _ => true
  | _ => false

private theorem compared (yes : Immediate g (.equalViews dst a b))
    (req : k ∈ usedBy g (.equalViews dst a b)) : Valid g.records k.1 k.2 := by
  dsimp only [usedBy] at req
  split at req <;> try contradiction
  rename_i t hit
  cases List.mem_singleton.mp req
  dsimp only [Immediate] at yes
  simp only [hit,Ty.octetCarrier,Ty.byteCarrier,Ty.isByteView,Ty.isIntegerSlice] at yes
  cases t <;> first | rfl | simp [Ty.intDomain?] at yes

theorem Immediate.used (yes : Immediate g op) (local_ : delayed op = false) (req : k ∈ usedBy g op) :
    Valid g.records k.1 k.2 := by
  dutyCases op at req
  case equalViews => exact compared yes req
  case copyWithin | copyFromSlice | fillRange.some =>
    obtain ⟨t,ty,copy,forget⟩ := yes
    rw [ty] at req
    rcases List.mem_cons.mp req with rfl | rest
    · exact copy
    · cases List.mem_singleton.mp rest; exact forget
  case extendWithin | appendSlice | fillRange.none =>
    obtain ⟨t,ty,copy⟩ := yes
    rw [ty] at req
    cases List.mem_singleton.mp req; exact copy
  case call | clear | drop => contradiction
  all_goals cases List.mem_singleton.mp req; exact yes

/-- Only reads can change homes. Their declared types determine both
    the immediate check and the ordered list of structural duties. -/
private theorem mapped {r : ReadMap} (ty : r.Typed g.slots) (op : Op) :
    Immediate g (r.operation op) = Immediate g op ∧ usedBy g (r.operation op) = usedBy g op := by
  cases op
  case' scalar _ expr => cases expr
  case' fillRange _ first _ _ => cases first
  case' object op | host op | protocol op | bank op | destination op => cases op
  case' relateRefs relation _ _ _ => cases relation
  case' object.fill | hashRef | relateRefs.equal | relateRefs.compare | equalViews =>
    dsimp only [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,
      pure_bind,Immediate,usedBy]
    rw [Allocation.view ty.places]
  all_goals exact ⟨rfl,rfl⟩

theorem Immediate.remap {r : ReadMap} (yes : Immediate g op) (ty : r.Typed g.slots) : Immediate g (r.operation op) :=
  (mapped ty op).1.symm ▸ yes

theorem used_remap {r : ReadMap} (ty : r.Typed g.slots) (op : Op) : usedBy g (r.operation op) = usedBy g op :=
  (mapped ty op).2

theorem immediate_place (valid : Valid g.records .duplicate (g.ty dst)) : Immediate g (Op.readPlace dst src t path) := by
  unfold Op.readPlace
  split
  · exact valid
  split <;> first | trivial | exact valid

theorem bulk (found : Requirements.bulkUses op = some (dst,ks)) (ty : g.ty dst = .buf t)
    (copy : Requirements.Property.duplicate ∈ ks → Valid g.records .duplicate t)
    (forget : Requirements.Property.forget ∈ ks → Valid g.records .forget t) : Immediate g op := by
  cases op
  case' fillRange _ first _ _ => cases first
  all_goals cases found
  all_goals first
    | exact ⟨t,ty,copy List.mem_cons_self,forget (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    | exact ⟨t,ty,copy List.mem_cons_self⟩

end Vive.Core.Check.OperandScope
