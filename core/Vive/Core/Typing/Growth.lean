-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Nominals
import Vive.Core.Dependents.Closure
import Vive.Core.TypeGrowth.Completeness

/-! A growing parameter edge is legal only when its target cannot reach
    its source. Components containing only bare forwarding are legal. -/
namespace Vive.Core.Typing.Nominals

open TypeGrowth (Vertex Edge)

inductive Path (es : List Edge) : Vertex → Vertex → Prop
  | refl : Path es v v
  | link : edge ∈ es → Path es edge.dst v → Path es edge.src v

def Admitted (rs : List Record) : Prop :=
  ∀ edge ∈ dependencies rs, edge.grows → ¬ Path (dependencies rs) edge.dst edge.src

private def pairs (es : List Edge) := es.map fun e => (e.src,e.dst)

theorem reaches (es : List Edge) (target : Vertex) :
    ∃ xs, dependents (pairs es) [target] = .ok xs ∧ ∀ src, src ∈ xs ↔ Path es src target := by
  obtain ⟨xs,done⟩ := dependents_total (pairs es) [target]
  refine ⟨xs,done,fun v => ⟨?_,?_⟩⟩
  · apply dependents_generated done (fun u => Path es u target)
    · simp [Path.refl]
    intro a b link path
    obtain ⟨edge,he,eq⟩ := List.mem_map.mp link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .link he path
  intro h
  induction h with
  | refl => exact (dependents_closed done).1 List.mem_cons_self
  | link he _ ih => exact (dependents_closed done).2 _ _ (List.mem_map_of_mem he) (ih done)

private theorem path_rank (ok : Ranked rs rank) (path : Path (dependencies rs) u v) : rank u ≤ rank v := by
  induction path with
  | refl => exact Nat.le_refl _
  | link mem _ ih => have := ok _ mem; omega

theorem Ranked.admitted (ok : Ranked rs rank) : Admitted rs := by
  intro e mem grows back
  have rises := ok e mem
  have falls := path_rank ok back
  simp only [grows,if_true] at rises
  omega

private theorem path (p : TypeGrowth.Path es x y n) : Path es x y := by
  induction p with
  | empty => exact .refl
  | edge mem _ ih => exact .link mem ih

theorem checked_iff : TypeGrowth.check (dependencies rs) = .ok () ↔ Admitted rs := by
  constructor
  · intro done
    exact Ranked.admitted (rank := TypeGrowth.rank _) (fun _ mem => TypeGrowth.supports done mem)
  intro ok
  apply (TypeGrowth.indexed _).mpr
  intro e mem
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨grow,_,cycle⟩ := (TypeGrowth.bad_iff mem).mp bad
  exact ok e mem grow (path cycle)

theorem admits_iff : admits rs ↔ Admitted rs := by
  simp only [admits]
  split
  · rename_i noneGrow
    refine ⟨fun _ e he grows => ?_,fun _ => rfl⟩
    have : (dependencies rs).any (·.grows) := List.any_eq_true.mpr ⟨e,he,grows⟩
    simp [this] at noneGrow
  split
  · rename_i ranked
    have r : Ranked rs (fun v => (order rs).getD v.1 0) := fun e mem => of_decide_eq_true (List.all_eq_true.mp ranked e mem)
    exact ⟨fun _ => r.admitted,fun _ => rfl⟩
  rw [Option.isNone_iff_eq_none,←TypeGrowth.check_ok _ TypeGrowth.why]
  exact checked_iff

instance : Decidable (Admitted rs) := decidable_of_iff _ admits_iff

theorem Admitted.ranks (ok : Admitted rs) :
    ∃ rank limit, Ranked rs rank ∧ ∀ v, rank v ≤ limit := by
  let es := dependencies rs
  exact ⟨TypeGrowth.rank es,(TypeGrowth.index es).size,fun _ mem =>
    TypeGrowth.supports (checked_iff.mpr ok) mem,TypeGrowth.rank_le es⟩

end Vive.Core.Typing.Nominals
