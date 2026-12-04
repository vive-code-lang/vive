-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Flow

/-! Sequential scope changes through the production solver’s source-ordered loops. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

def Along (needs : Scope → α → Prop) (advance : Scope → α → Scope) : Scope → List α → Prop
  | _, [] => True
  | bs, x :: xs => needs bs x ∧ Along needs advance (advance bs x) xs

theorem universal (xs : List α) (step : ∀ x ∈ xs, ∀ bs, needs bs x) : Along needs advance bs xs := by
  induction xs generalizing bs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨step x List.mem_cons_self _, ih (fun y m => step y (List.mem_cons_of_mem _ m))⟩

def Continues (r : Origin) (start stop : Scope) (op : Solve (ForInStep α)) :=
  ∀ q v z, Reads op q v z → (∃ a, v = .yield a) ∧ Flow r start stop q z

theorem yield_ok (x : α) : Continues r bs bs (pure (.yield x)) := by
  intro q out z h
  cases h
  exact ⟨⟨x,rfl⟩,fixed rfl rfl⟩

theorem proceed {op : Solve α} {k : α → Solve (ForInStep β)}
    (first : Achieves r start mid op) (more : ∀ x, Continues r mid stop (k x)) :
    Continues r start stop (op >>= k) := by
  intro q out z h
  obtain ⟨x,w,ok,run⟩ := (reads_bind ..).mp h
  obtain ⟨same,next⟩ := more x _ _ _ run
  exact ⟨same,fun p => next (first.success ok p)⟩

private theorem each_list {needs : Scope → α → Prop} {advance : Scope → α → Scope}
    (xs : List α) (step : (x : α) → x ∈ xs → β → Solve (ForInStep β)) (done_ : Along needs advance bs xs)
    (visit : ∀ x mem prev env, needs env x → Continues r env (advance env x) (step x mem prev)) :
    Achieves r bs (xs.foldl advance bs) (forIn' xs seed step) := by
  induction xs generalizing bs seed with
  | nil => change Checks r bs (pure seed); exact Relates.pure _
  | cons x xs ih =>
    rw [List.forIn'_cons]
    constructor
    intro q out z run ok
    obtain ⟨status,u,first,tail⟩ := (reads_bind ..).mp run
    obtain ⟨⟨prev,rfl⟩,next⟩ := visit _ _ _ _ done_.1 _ _ _ first
    have law := ih (seed := prev) (fun y mem => step y (List.mem_cons_of_mem _ mem))
      done_.2 (fun y mem => visit y (List.mem_cons_of_mem _ mem))
    exact law.success tail (next ok)

theorem each {needs : Scope → α → Prop} {advance : Scope → α → Scope}
    {xs : Array α} {step : (x : α) → x ∈ xs → β → Solve (ForInStep β)} (ok : Along needs advance bs xs.toList)
    (visit : ∀ x mem prev env, needs env x → Continues r env (advance env x) (step x mem prev)) :
    Achieves r bs (xs.toList.foldl advance bs) (forIn' xs seed step) := by
  have h := each_list (seed := seed) xs.toList (fun x mem => step x (by simpa using mem)) ok (fun x _ => visit x _)
  rw [Array.forIn'_toList] at h
  exact h

theorem loop {needs : Scope → α → Prop} {advance : Scope → α → Scope}
    {xs : Array α} {step : α → β → Solve (ForInStep β)} (ok : Along needs advance bs xs.toList)
    (visit : ∀ x ∈ xs, ∀ prev env, needs env x → Continues r env (advance env x) (step x prev)) :
    Achieves r bs (xs.toList.foldl advance bs) (forIn xs seed step) :=
  each (step := fun x _ => step x) ok visit

end ViveProofs.Inference.Origins
