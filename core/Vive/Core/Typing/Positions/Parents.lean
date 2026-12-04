-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Destruction

/-! When a product is opened, a nested position obtains a live
    parent by direct role selection or by projection from its anchor. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {src : Roots} {i j : Nat}

private theorem selected {r : Record} (field : r.fieldOrigin? k src = some p) : p ∈ src.roots := by
  cases src with
  | exact => cases Option.some.inj field; exact .head _
  | alternatives => contradiction
  | product a b =>
    obtain ⟨roles,decl,got⟩ := Option.bind_eq_some.mp field
    obtain ⟨⟨m,n⟩,_,values⟩ := Option.bind_eq_some.mp decl
    cases values
    cases x : k == m <;> cases y : k == n <;> simp [List.lookup,x,y] at got
    all_goals simp [LoanOrigin.roots,←got]

theorem Position.live (pos : Position g f parent slot i other) (named : g.roots i = some src)
    (has : ∀ k ∈ other.roots, Holds f k true) (root : j ∈ src.roots) : Holds f j true := by
  obtain ⟨anchor,own,r,_,base,chosen,role⟩ := pos
  rw [named] at own
  have same : j = anchor := by
    cases src <;> try contradiction
    cases Option.some.inj own
    exact List.mem_singleton.mp root
  subst j
  split at role
  · rw [role]; exact has base (selected chosen)
  obtain ⟨_,_,retained⟩ := role
  exact ⟨_,retained,rfl⟩

def OpenFields (g : Env) : Op → Prop
  | .unpack w ids | .caseOf w _ ids false => g.roots w = none → ∀ i ∈ ids, g.roots i = none
  | _ => True

theorem Product.opened (fields : Product g f w ids false) (ok : g.roots w = none → ∀ i ∈ ids, g.roots i = none)
    (field : i ∈ ids) (data_ : (g.ty i).isLoan = false) (at_ : g.roots i = some src) (parent : j ∈ src.roots) :
    Holds f j true := by
  cases name : g.roots w
  · rw [ok name _ field] at at_
    contradiction
  rename_i origin
  obtain ⟨requires,_,roles⟩ := fields origin (by simp [name])
  obtain ⟨idx,bound,eq⟩ := List.mem_iff_getElem.mp field
  have place := roles (i,idx) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨bound,eq⟩))
  simp only [data_,Bool.false_eq_true,↓reduceIte] at place
  exact (place (by simp [at_])).1.live at_ (fun k hit => (requires k hit).1) parent

private theorem targetIndex (names : (g.caller.slots.map (·.name)).Nodup) (layout : g.slots = g.caller.slots.toArray)
    (inside : j < g.slots.size) : (g.caller.slots.map (·.name)).idxOf (g.slot j).name = j := by
  have hit : g.caller.slots[j]? = some (g.slot j) := by
    have pos : j < g.caller.slots.length := by simpa [layout] using inside
    simp [Env.slot,layout,pos]
  have second := named_index names (List.mem_of_getElem? hit)
  symm
  apply List.getElem?_inj (by simpa [layout] using inside) names
  simp [hit,second]

theorem Ticket.located (ticket : Ticket g i view) (names : (g.caller.slots.map (·.name)).Nodup)
    (layout : g.slots = g.caller.slots.toArray) (bound : view < g.slots.size) : g.roots i = some (.exact view none) := by
  obtain ⟨o,named,exact_⟩ := Option.bind_eq_some.mp ticket.2.1
  cases o <;> cases exact_
  unfold Env.roots origins
  rw [named]
  change some (.exact ((g.caller.slots.map (·.name)).idxOf (g.slot view).name) none : Roots) = _
  rw [targetIndex names layout bound]

theorem Ticket.parent (ticket : Ticket g i view) (sig : Signature g) (layout : g.slots = g.caller.slots.toArray)
    (bound : view < g.slots.size) : g.roots i = some (.exact view none) :=
  ticket.located (by simpa [layout] using sig.2.1) layout bound

theorem Positioned.move (old : Positioned g f) (sig : Signature g) (bound : a < g.slots.size)
    (same : g.ty i = g.ty a) (data_ : (g.ty i).isLoan = false) (at_ : g.roots i = some src)
    (input : f[a]? = some (.loan src)) : ∀ j ∈ src.roots, Holds f j true := by
  have kind := sig.scoped (roots_bound at_) (by simp [at_]) data_
  rw [same] at kind data_
  have pos := (sig.declared bound).2.named kind
  have located : (g.roots a).isSome := by simpa [Env.roots,origins] using pos
  obtain ⟨origin,found⟩ := Option.isSome_iff_exists.mp located
  obtain ⟨assigned,roots⟩ := old a origin data_ found ⟨_,input,rfl⟩
  cases SlotState.loan.inj (Option.some.inj (input.symm.trans assigned))
  exact roots

end Vive.Core.Typing
