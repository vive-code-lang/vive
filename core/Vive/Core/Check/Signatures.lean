-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Contract
import Vive.Core.Check.Declared

/-! Callable signatures checked in the intermediate unit survive
    resolution, allocation and registration in the final procedure. -/

namespace Vive.Core

namespace Admission

private theorem metadata (hit : contract q = declaredContract rs d) :
    q.nativeLeaf = d.nativeLeaf ∧ q.isMethod = d.isMethod ∧ q.params = d.params := by
  unfold declaredContract at hit
  split at hit
  all_goals
    have leaf := congrArg Proc.nativeLeaf hit
    have method := congrArg Proc.isMethod hit
    have params := congrArg Proc.params hit
    exact ⟨leaf,method,params⟩

theorem Origin.Produces.method_parameter {o : Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) :
    q.decl.params.isEmpty = false := by
  obtain ⟨d,h,same⟩ := done.contract member
  obtain ⟨l,m,args⟩ := metadata same
  rw [l] at leaf
  rw [m] at method
  rw [args]
  exact Check.method_parameter (Check.local_decl (Check.declaration_local done.declarations h)).1 leaf method

private theorem from_argument (hit : contract q = declaredContract rs d) (arg : a ∈ q.args) :
    ∃ s ∈ d.args, s.ty = a.ty := by
  have keys := congrArg Proc.args hit
  unfold declaredContract at keys
  split at keys
  · change q.args = d.args at keys
    exact ⟨a,keys ▸ arg,rfl⟩
  change q.args = d.args.map (Slot.resolveUses rs) at keys
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp (keys ▸ arg)
  exact ⟨s,h,rfl⟩

theorem Origin.Produces.source_argument {o : Origin} (done : o.Produces p concrete excluded checked)
    (member : q ∈ checked.procs) (arg : a ∈ q.decl.args) :
    Typing.SlotType p.records q.decl.params a.ty := by
  obtain ⟨d,h,same⟩ := done.contract member
  obtain ⟨s,k,ty⟩ := from_argument same arg
  rw [← done.records, (metadata same).2.2,← ty]
  exact Check.declaration_type done.declarations h (List.mem_append_left _ k)

end Admission

theorem check_method_parameter (done : check p = .ok checked) (member : q ∈ checked.procs)
    (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) : q.decl.params.isEmpty = false := by
  obtain ⟨_,made⟩ := check_bodies done
  exact made.method_parameter member leaf method

theorem KeyLower.ConcreteImage.recheck_method_parameter {image : KeyLower.ConcreteImage}
    (done : image.recheck = .ok checked) (member : q ∈ checked.procs)
    (leaf : q.decl.nativeLeaf = none) (method : q.decl.isMethod) : q.decl.params.isEmpty = false := by
  obtain ⟨_,made⟩ := image.recheck_bodies done
  exact made.method_parameter member leaf method

end Vive.Core
