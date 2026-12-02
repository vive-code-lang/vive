-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Nominals
import Vive.Core.CallEffects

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

private theorem reaches (es : List Edge) (target : Vertex) :
    ∃ xs, dependents (pairs es) [target] = .ok xs ∧ ∀ src, src ∈ xs ↔ Path es src target := by
  classical
  let allowed := (target :: es.map Edge.src).filter fun src => decide (Path es src target)
  have seeds : [target] ⊆ allowed := by simp [allowed,Path.refl]
  have edges : ∀ a b, (a,b) ∈ pairs es → b ∈ allowed → a ∈ allowed := by
    intro a b link member
    obtain ⟨edge,he,eq⟩ := List.mem_map.mp link
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact List.mem_filter.mpr ⟨.tail _ (List.mem_map_of_mem he),
      decide_eq_true (Path.link he (of_decide_eq_true (List.mem_filter.mp member).2))⟩
  obtain ⟨xs,done,sub⟩ := dependents_least seeds edges
  refine ⟨xs,done,fun v => ⟨fun mem => of_decide_eq_true (List.mem_filter.mp (sub mem)).2,?_⟩⟩
  intro h
  induction h with
  | refl =>
    apply Decidable.byContradiction; intro miss
    exact (unaffected_calls done miss).1 List.mem_cons_self
  | link he _ ih =>
    apply Decidable.byContradiction; intro miss
    exact (unaffected_calls done miss).2 _ (List.mem_map_of_mem he) (ih seeds edges done sub)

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

private def order (rs : List Record) : Vertex → Nat :=
  let indices := Std.HashMap.ofList ((rs.reverse.zipIdx).map fun (r,i) => (r.name,i))
  fun v => indices.getD v.1 0

/-- Acyclic declarations usually arrive in dependency order. Check that
    ranking once. On recursive layouts only growing edges need a path test. -/
def admits (rs : List Record) :=
  let es := dependencies rs
  if !es.any (·.grows) then true else
  let r := order rs
  if es.all (fun e => decide (r e.src + (if e.grows then 1 else 0) ≤ r e.dst)) then true else
  let edges := pairs es
  es.all fun e => !e.grows || !(dependents edges [e.src]).toOption.any (·.contains e.dst)

theorem admits_iff : admits rs ↔ Admitted rs := by
  simp only [admits]
  split
  · rename_i noneGrow
    refine ⟨fun _ e he grows => ?_,fun _ => rfl⟩
    have : (dependencies rs).any (·.grows) := List.any_eq_true.mpr ⟨e,he,grows⟩
    simp [this] at noneGrow
  split
  · rename_i ranked
    have r : Ranked rs (order rs) := fun e mem => of_decide_eq_true (List.all_eq_true.mp ranked e mem)
    exact ⟨fun _ => r.admitted,fun _ => rfl⟩
  simp only [List.all_eq_true,Admitted]
  apply forall_congr'; intro e
  apply forall_congr'; intro _
  obtain ⟨_,ok,spec⟩ := reaches (dependencies rs) e.src
  cases e.grows <;> simp [ok,spec,Except.toOption]

instance : Decidable (Admitted rs) := decidable_of_iff _ admits_iff

/-- Count parameter positions that this vertex cannot reach. Along a
    growing edge at least the source itself becomes unreachable. -/
private noncomputable def rankOf (es : List Edge) (vs : List Vertex) (u : Vertex) : Nat := by
  classical
  exact (vs.filter fun v => decide (¬Path es u v)).length

private theorem step_rank (here : e ∈ es) (vs : List Vertex) :
    rankOf es vs e.src ≤ rankOf es vs e.dst ∧
      (e.src ∈ vs → ¬Path es e.dst e.src → rankOf es vs e.src < rankOf es vs e.dst) := by
  classical
  induction vs with
  | nil => simp [rankOf]
  | cons x xs ih =>
    have incl : Path es e.dst x → Path es e.src x := Path.link here
    by_cases a : Path es e.src x <;> by_cases b : Path es e.dst x <;>
      simp [rankOf,a,b] at ih ⊢
    · exact ⟨ih.1,fun hit no => hit.elim (fun eq => (no (eq ▸ b)).elim) (fun rest => ih.2 rest no)⟩
    · constructor; omega; intro _ _; omega
    · exact (a (incl b)).elim
    exact ⟨ih.1,fun hit no => hit.elim (fun eq => (a (eq ▸ Path.refl)).elim) (fun rest => ih.2 rest no)⟩

theorem Admitted.ranks (ok : Admitted rs) :
    ∃ rank limit, Ranked rs rank ∧ ∀ v, rank v ≤ limit := by
  let es := dependencies rs
  let vs := es.map Edge.src
  refine ⟨rankOf es vs,vs.length,?_,fun v => List.length_filter_le _ _⟩
  intro e he
  obtain ⟨le,lt⟩ := step_rank he vs
  split
  · rename_i grows
    exact lt (List.mem_map_of_mem he) (ok _ he grows)
  exact le

end Vive.Core.Typing.Nominals
