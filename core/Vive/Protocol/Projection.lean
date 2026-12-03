-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Link
import Vive.Frame

/-! Recover the selected component of a successful linked operation.
    The untouched components keep both their types and their stores. -/
namespace Vive

open Language

variable {r : Rules T A C} {s : Rules U B K}
    {rt : Runtime X A C E G} {st : Runtime Y B K F W}

theorem Link.split_right (cut : (rules r s).split k t = some (l,h)) :
    s.split k.2 t.2 = some (l.2,h.2) := by
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some.mp cut
  obtain ⟨⟨_,_⟩,hit,pair⟩ := Option.bind_eq_some.mp rest
  cases pair
  exact hit

theorem Link.join_right (cut : (rules r s).join k l h = some t) :
    s.join k.2 l.2 h.2 = some t.2 := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp cut
  obtain ⟨_,hit,pair⟩ := Option.bind_eq_some.mp rest
  cases pair
  exact hit

theorem Link.untouched_right
    (permit : (rules r s).prim (.inl op) before = some arms)
    (branch : pick arms ok = some after)
    (ran : (runtime rt st).prim (.inl op) x g e = some (.next ok y h)) :
    after.2 = before.2 ∧ h.2 = g.2 := by
  obtain ⟨opts,_,rfl⟩ := Option.map_eq_some'.mp permit
  obtain ⟨result,_,map⟩ := Option.map_eq_some'.mp ran
  cases result <;> cases map
  cases ok <;> obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp branch <;> exact ⟨rfl,rfl⟩

theorem Link.taken_right
    (permit : (rules r s).prim (.inr op) before = some arms)
    (branch : pick arms ok = some after)
    (ran : (runtime rt st).prim (.inr op) x g e = some (.next ok y h)) :
    ∃ opts, s.prim op before.2 = some opts ∧ pick opts ok = some after.2 ∧
      st.prim op x.2 g.2 e.2 = some (.next ok y.2 h.2) := by
  obtain ⟨opts,hit,rfl⟩ := Option.map_eq_some'.mp permit
  obtain ⟨result,eff,map⟩ := Option.map_eq_some'.mp ran
  cases result <;> cases map
  cases ok <;> obtain ⟨_,hit',rfl⟩ := Option.map_eq_some'.mp branch <;> exact ⟨opts,hit,hit',eff⟩

theorem Link.wait_right (wait : (runtime rt st).prim (.inr op) x g e = some .wait) :
    st.prim op x.2 g.2 e.2 = some .wait := by
  obtain ⟨result,eff,map⟩ := Option.map_eq_some'.mp wait
  cases result <;> cases map
  exact eff

theorem Frame.taken
    (permit : (rules r).prim op (some t) = some arms)
    (branch : pick arms ok = some after)
    (ran : (runtime rt).prim op (some x) g e = some (.next ok y h)) :
    ∃ opts u z, r.prim op t = some opts ∧ pick opts ok = some u ∧ after = some u ∧
      rt.prim op x g e = some (.next ok z h) := by
  obtain ⟨opts,hit,rfl⟩ := Option.map_eq_some'.mp permit
  obtain ⟨result,eff,map⟩ := Option.map_eq_some'.mp ran
  cases result <;> cases map
  cases ok <;> obtain ⟨_,chosen,rfl⟩ := Option.map_eq_some'.mp branch <;> exact ⟨opts,_,_,hit,chosen,rfl,eff⟩

theorem Frame.wait (wait : (runtime rt).prim op x g e = some .wait) :
    ∃ z, rt.prim op z g e = some .wait := by
  cases x with
  | none => cases wait
  | some z =>
    obtain ⟨result,eff,map⟩ := Option.map_eq_some'.mp wait
    cases result <;> cases map
    exact ⟨z,eff⟩

end Vive
