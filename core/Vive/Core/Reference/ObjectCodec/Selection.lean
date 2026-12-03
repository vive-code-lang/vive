-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Resolve
import Vive.Core.Typing.Operands

namespace Vive.Core.Reference.ObjectCodec
open ObjectShape (Projection)

/-- A typed projection ties the two descriptor slots to actual
    source types and selects member ordinals at the declared stride. -/
structure Declaration (g : Typing.Env) (dst src : Nat) (pr : Projection) where
  outer : Ty
  target : Ty
  mutable : Bool
  parentMutable : Bool
  input : g.ty src = .view parentMutable outer
  output : g.ty dst = .view mutable target
  permission : mutable → parentMutable
  place : dst < g.slots.size
  element : ObjectShape
  route : Route
  resolution : Resolution g.records outer target pr element route

private theorem view {t : Ty} (typed : t.isTypedView) : ∃ perm x, t = .view perm x := by
  cases t <;> try contradiction
  exact ⟨_, _, rfl⟩

private theorem occupied {g : Typing.Env} (kind : (g.ty i).isTypedView) : i < g.slots.size := by
  by_cases inside : i < g.slots.size
  · exact inside
  simp only [Typing.Env.ty, Typing.Env.slot, getElem?_neg g.slots i inside, Option.getD_none] at kind
  contradiction

/-- No further layout assumption is needed to recover the field or
    array selected by the type checker. -/
theorem declaration (ok : Typing.Object g (.project dst src idx pr)) : Nonempty (Declaration g dst src pr) := by
  obtain ⟨output, input, permission, exact_⟩ := ok
  have bound := occupied output
  obtain ⟨a, from_, ty⟩ := view input
  obtain ⟨b, to_, ty'⟩ := view output
  rw [ty, ty'] at permission exact_
  change (ObjectShape.projection g.records from_ to_ pr.path).toOption = some pr at exact_
  have result (action : Result Projection) (hit : action.toOption = some pr) : action = .ok pr := by
    cases action <;> cases hit; rfl
  have made := result _ exact_
  have borrowed : b → a := by cases a <;> cases b <;> simp [Ty.isExclusiveView] at *
  obtain ⟨_, s, route, resolved⟩ := resolved made
  exact ⟨⟨from_, to_, b, a, ty, ty', borrowed, bound, s, route, resolved⟩⟩

theorem Declaration.same (member : Declaration g dst src pr) (shape : ObjectShape.describes g.records s member.target) :
    s = member.element := Except.ok.inj ((generated shape).symm.trans member.resolution.destination)

theorem Declaration.reader (d : Declaration g dst src pr) (use : Typing.Object g (.read resultSlot dst arg s)) :
    s = d.element := by
  obtain ⟨_, ty, shape⟩ := use
  rw [d.output] at ty
  have same : d.target = g.ty resultSlot := Option.some.inj ty
  exact d.same (by rwa [same])

theorem Declaration.writer (d : Declaration g dst src pr) (use : Typing.Object g (.write dst arg resultSlot s)) :
    d.parentMutable ∧ s = d.element := by
  obtain ⟨ty, shape⟩ := use
  rw [d.output] at ty
  obtain ⟨mut_, same⟩ := Ty.view.inj ty
  exact ⟨d.permission mut_, d.same (by rwa [same])⟩

end Vive.Core.Reference.ObjectCodec
