-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Purity.Reach

/-! The traversal accepts exactly a locally valid reachable subgraph.
    Its result is the union of references supplied by that subgraph. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open CallClosure (Index Names Visit walk)

def Decides (value : Except String β) (criterion : Prop) (output : β → Prop) :=
  match value with
  | .error _ => ¬criterion
  | .ok result => criterion ∧ output result

theorem Decides.accepts {x : Except String β} {post : β → Prop} (h : Decides x p post) :
    (∃ y, x = .ok y) ↔ p := by
  cases x with
  | error _ => simp [show ¬p from h]
  | ok y => simp [h.1]

theorem Decides.yields {x : Except String β} {post : β → Prop} (h : Decides x p post) (ok : x = .ok y) :
    p ∧ post y := by rw [ok] at h; exact h

def Extended (g : Graph α) (v : α) (pending : List String) (roots : Names) (out : List String × Names) :=
  (∀ k, k ∈ out.1 ↔ k ∈ pending ∨ g.calls v k) ∧ (∀ k, k ∈ out.2 ↔ k ∈ roots ∨ g.supplies v k)

def Accepts (g : Graph α) (visit : Visit α) :=
  ∀ v pending roots, Decides (visit v pending roots) (g.valid v) (Extended g v pending roots)

def Output (g : Graph α) (scope : String → Prop) (roots out : Names) :=
  ∀ k, k ∈ out ↔ k ∈ roots ∨ Supplied g scope k

theorem walk_decides (g : Graph α) (visit : Visit α) (accepts : Accepts g visit)
    (seen : Names) (pending : List String) (roots : Names) :
    Decides (walk g.index visit seen pending roots)
      (Legal g (Active g seen pending)) (Output g (Active g seen pending) roots) := by
  induction seen,pending,roots using CallClosure.walk.induct g.index visit with
  | case1 seen roots => rw [walk,unseeded]; simp [Decides,Legal,Output,Supplied]
  | case2 seen roots n rest known ih =>
    rw [walk,if_pos known,skip (Std.HashSet.mem_iff_contains.mpr known)]
    exact ih
  | case3 seen roots n rest fresh miss =>
    rw [walk,if_neg fresh,miss]
    intro legal
    obtain ⟨_,hit,_⟩ := legal n (first (by simpa [Std.HashSet.mem_iff_contains] using fresh))
    rw [miss] at hit; cases hit
  | case4 seen roots n rest fresh v hit msg fail =>
    rw [walk,if_neg fresh,hit]
    simp only [fail]
    intro legal
    obtain ⟨_,val,good⟩ := legal n (first (by simpa [Std.HashSet.mem_iff_contains] using fresh))
    cases Option.some.inj (val.symm.trans hit)
    have rejected := accepts v rest roots
    rw [fail] at rejected
    exact rejected good
  | case5 seen roots n rest fresh v hit next out ok ih =>
    obtain ⟨valid,calls,supplies⟩ := (accepts v rest roots).yields ok
    change ∀ k, k ∈ out ↔ k ∈ roots ∨ g.supplies v k at supplies
    change ∀ k, k ∈ next ↔ k ∈ rest ∨ g.calls v k at calls
    have path := advance (by simpa [Std.HashSet.mem_iff_contains] using fresh) hit calls
    rw [walk,if_neg fresh,hit,path]
    simp only [ok]
    rw [legal_cons hit, and_iff_right valid]
    suffices Output g (fun k => k = n ∨ Active g (seen.insert n) next k) roots =
        Output g (Active g (seen.insert n) next) out by rw [this]; exact ih
    funext result
    unfold Output
    simp only [supplies_cons hit,supplies,or_assoc]

theorem decides (g : Graph α) (visit : Visit α) (check : Accepts g visit)
    (pending : List String) (base : String → Prop) (names : ∀ k, k ∈ pending ↔ base k) :
    Decides (walk g.index visit {} pending {}) (Legal g (Reach g base))
      (fun out => ∀ k, k ∈ out ↔ Supplied g (Reach g base) k) := by
  have h := walk_decides g visit check {} pending {}
  have scope : Active g {} pending = Reach g base := by unfold Active Reach; rw [predicate names]
  rw [scope] at h
  unfold Output at h
  simpa using h

end ViveProofs.Inference.Templates.Purity
