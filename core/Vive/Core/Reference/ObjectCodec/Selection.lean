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
theorem declaration (typed : (g.ty dst).isTypedView) (ok : Typing.Object g (.project dst src idx pr)) : Nonempty (Declaration g dst src pr) := by
  obtain ⟨output, input, permission, exact_⟩ := ok
  have bound := occupied typed
  obtain ⟨a, from_, ty⟩ := view input
  obtain ⟨b, to_, ty'⟩ := view typed
  rw [ty, ty'] at permission exact_
  change (ObjectShape.projection g.records from_ to_ pr.path).toOption = some pr at exact_
  have result (action : Result Projection) (hit : action.toOption = some pr) : action = .ok pr := by
    cases action <;> cases hit; rfl
  have made := result _ exact_
  have borrowed : b → a := by cases a <;> cases b <;> simp [Ty.isExclusiveView] at *
  obtain ⟨_, s, route, resolved⟩ := resolved made
  exact ⟨⟨from_, to_, b, a, ty, ty', borrowed, bound, s, route, resolved⟩⟩

structure ByteDeclaration (g : Typing.Env) (dst src : Nat) (pr : Projection) where
  outer : Ty
  parentMutable : Bool
  input : g.ty src = .view parentMutable outer
  output : (g.ty dst).isByteView
  permission : (g.ty dst).isExclusiveView → parentMutable
  place : dst < g.slots.size
  member : ObjectShape
  fields : List Nat
  ty : Ty
  resolution : ByteResolution g.records outer pr member fields ty

theorem byteDeclaration (bytes : (g.ty dst).isByteView) (ok : Typing.Object g (.project dst src idx pr)) :
    Nonempty (ByteDeclaration g dst src pr) := by
  obtain ⟨_,input,permission,made⟩ := ok
  obtain ⟨a,outer,parent⟩ := view input
  rw [parent] at made permission
  have bound : dst < g.slots.size := by
    by_cases inside : dst < g.slots.size
    · exact inside
    simp only [Typing.Env.ty, Typing.Env.slot, getElem?_neg g.slots dst inside, Option.getD_none] at bytes
    contradiction
  have result : (ObjectShape.selectWindow g.records outer none pr.path).toOption = some pr := by
    cases t : g.ty dst <;> rw [t] at bytes made <;> first | contradiction | exact made
  cases h : ObjectShape.selectWindow g.records outer none pr.path <;> rw [h] at result
  · contradiction
  cases result
  obtain ⟨_,s,keys,ty,route⟩ := byteResolved h
  have edit : (g.ty dst).isExclusiveView → a := by
    intro writable
    have h := permission writable
    cases a <;> first | rfl | contradiction
  exact ⟨⟨outer,a,parent,bytes,edit,bound,s,keys,ty,route⟩⟩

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
