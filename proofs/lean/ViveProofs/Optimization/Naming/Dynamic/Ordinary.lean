-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Rank
import ViveProofs.Optimization.Naming.Collection
import Vive.Core.IR.Traversal

/-! The source effect inventory defines only inputs, literals, instruction results and vacancies. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
private def All (writes : List (Nat × Definition)) := ∀ i v, (i,.value v) ∈ writes → Ground v

private def Good (e : SiteEffects) := All e.success ∧ All e.refusal

private theorem empty : Good { reads := rs } := by simp [Good,All]

private def Plain : Definition → Prop
  | .copy _ => True
  | .value v => Ground v

private theorem cons (rest : All ws) (fresh : Plain d) : All ((i,d)::ws) := by
  intro j v hit
  rcases List.mem_cons.mp hit with eq | old
  · cases eq; exact fresh
  exact rest _ _ old

private theorem Good.write (g : Good e) (fresh : Plain d) : Good (e.write side i d) := by
  cases side
  · exact ⟨g.1,cons g.2 fresh⟩
  exact ⟨cons g.1 fresh,g.2⟩

private theorem walk (xs : List α) (z : SiteEffects) (f : α → SiteEffects → Id (ForInStep SiteEffects))
    (good : Good z) (step : ∀ a s, Good s → ∃ u, f a s = .yield u ∧ Good u) : Good (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact good
  | cons a xs ih =>
    obtain ⟨u,eq,ok⟩ := step a z good
    rw [List.forIn_cons,eq,Id.bind_eq]
    exact ih u ok

private theorem primitive_ (op : Vive.Core.Op) (inputs) (word)
    (slot_ : ∀ e r i, Good e → Good (inputs e r i)) (word_ : ∀ e a, Good e → Good (word e a)) :
    Good (op.foldOperands {} inputs word) :=
  Operation.foldOperands_rel op (fun (e : SiteEffects) (_ : SiteEffects) => Good e) inputs inputs word word
    (a:={}) (b:={}) empty (fun r i x _ old => slot_ x r i old) (fun a x _ old => word_ x a old)

private theorem ordinary (pc : Nat) (ins : Vive.Core.Instr) : Good (footprint deferred pc ins ret clean calls retained) := by
  cases ins <;> try exact empty
  rename_i op y n
  simp only [footprint,Id.run,Id.bind_eq,Id.pure_eq]
  split
  · constructor
    · intro i v hit
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hit
      cases eq; trivial
    simp [All]
  split
  · apply walk
    · apply walk
      · exact empty (rs:=[])
      rintro ⟨i,j⟩ e ok
      dsimp only
      split <;> split <;> refine ⟨_,rfl,?_⟩ <;> try exact ok
      all_goals
        apply walk
        · exact ok
        intro ok_ g kept
        refine ⟨_,rfl,kept.write ?_⟩
        repeat' first | trivial | split
    intro w e ok
    refine ⟨_,rfl,?_⟩
    apply walk
    · exact ok
    intro arg s prev
    cases arg <;> exact ⟨_,rfl,prev⟩
  apply primitive_
  · intro e r i ok
    cases r <;> first | exact ok | exact empty | skip
    all_goals
      refine ⟨cons ok.1 ?_, ok.2⟩
      first | trivial | split <;> first | trivial | unfold literalValue; split <;> trivial
  intro e a ok
  cases a <;> exact ok

theorem writes (d : Proc) (code : Array Vive.Core.Instr) (calls keep) : PrimitiveWrites (configuration d code calls keep) := by
  intro pc side i v mem
  let effects := (collect (deferredLiteral d) code (active code) (returned d) (cleanup d) calls keep).1
  change (i,.value v) ∈ changes effects[pc]! side at mem
  have ok : Good effects[pc]! := by
    by_cases bound : pc < effects.size
    · have found := Array.mem_toList_iff.mpr (Array.getElem_mem bound)
      change effects[pc] ∈ (collect (deferredLiteral d) code _ _ _ _ _).1.toList at found
      rw [collected] at found
      obtain ⟨_,_,eq⟩ := List.mem_map.mp found
      rw [getElem!_pos effects pc bound,←eq,atPC]
      split <;> first | exact ordinary _ _ | exact empty
    rw [getElem!_neg effects pc bound]
    exact empty
  cases side <;> first | exact ok.1 _ _ mem | exact ok.2 _ _ mem | contradiction

end ViveProofs.Optimization.Naming.Dynamic
