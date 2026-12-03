-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Layout

/-! Upper bounds on generated locals and rows compose across the stateful emission pass. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

theorem ran {f : Build α} {g : α → Build β} (done : (f >>= g) s = .ok y out) :
    ∃ x mid, f s = .ok x mid ∧ g x mid = .ok y out := by
  cases e : f s with
  | ok x next => exact ⟨_,_,rfl,by simpa [bind,EStateM.bind,e] using done⟩
  | error _ _ => simp [bind,EStateM.bind,e] at done

theorem finish {f : Build α} (result : f.finish s = .ok (x,out)) : f s = .ok x out := by
  cases h : f s <;> simp_all [Surface.Pass.finish]

structure Growth (s t : State) (slots lines : Nat) : Prop where
  locals : t.locals.size ≤ s.locals.size + slots
  body : t.body.size ≤ s.body.size + lines

theorem Growth.refl (s : State) (x y) : Growth s s x y := ⟨by omega,by omega⟩

theorem Growth.plus (h : Growth s t a b) (k : Growth t u c d) : Growth s u (a+c) (b+d) := by
  obtain ⟨_,_⟩ := h; obtain ⟨_,_⟩ := k
  constructor <;> omega

theorem Growth.le (h : Growth s t a b) (wide : a ≤ c) (long : b ≤ d) : Growth s t c d := by
  obtain ⟨_,_⟩ := h; constructor <;> omega

theorem fresh_growth (h : fresh kind s = .ok n t) : Growth s t 0 0 := by
  obtain ⟨_,_,get_,rest⟩ := ran h
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj get_
  obtain ⟨⟨_,_⟩,_,_,rest⟩ := ran rest
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj rest
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem push_growth (h : push line s = .ok v t) : Growth s t 0 1 := by
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
  exact ⟨Nat.le_refl _,by simp⟩

theorem home_growth (h : home x s = .ok v t) : Growth s t 1 0 := by
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
  exact ⟨by simp,Nat.le_refl _⟩

theorem word_growth (h : frameWord s = .ok n t) : Growth s t 1 0 := by
  obtain ⟨_,_,get_,rest⟩ := ran h
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj get_
  dsimp only at rest
  cases e : s.vacantWords with
  | cons x xs =>
    simp only [e] at rest
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj rest
    exact ⟨Nat.le_add_right ..,Nat.le_refl _⟩
  | nil =>
    simp only [e,pure_bind] at rest
    obtain ⟨_,_,make,rest⟩ := ran rest
    obtain ⟨_,_,added,keep⟩ := ran rest
    obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj keep
    exact (fresh_growth make).plus (home_growth added)

theorem tick_zero (xs : List α) : weight (fun _ => 0) xs = 0 := by induction xs <;> simp_all

theorem rows {xs : List α} {f : α → Build Unit} (done : xs.forM f s = .ok v t)
    (ls rs : α → Nat) (one : ∀ x ∈ xs, ∀ s t v, f x s = .ok v t → Growth s t (ls x) (rs x)) :
    Growth s t (weight ls xs) (weight rs xs) := by
  induction xs generalizing s with
  | nil => obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj done; exact .refl ..
  | cons a as ih =>
    obtain ⟨_,_,h,k⟩ := ran done
    exact (one a List.mem_cons_self _ _ _ h).plus (ih k (fun x m => one x (List.mem_cons_of_mem a m)))

theorem forM_eq (xs : Array α) (f : α → Build Unit) : xs.forM f = xs.toList.forM f := by
  unfold Array.forM
  rw [←Array.foldlM_toList]
  generalize xs.toList = ls
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons,List.forM_cons]
    congr 1
    funext u
    cases u
    exact ih

private theorem relabeled (h : relabel map ln s = .ok v t) : Growth s t 0 0 := by
  unfold relabel at h
  cases e : (Source.statement ln.words).1 <;> simp only [e] at h
  · obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h
    exact .refl ..
  obtain ⟨_,_,make,ret⟩ := ran h
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj ret
  exact fresh_growth make

private theorem labels {xs : List Line} (h : xs.foldlM relabel map s = .ok v t) : Growth s t 0 0 := by
  induction xs generalizing s map with
  | nil => obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h; exact .refl ..
  | cons x xs ih =>
    obtain ⟨_,_,one,next⟩ := ran h
    exact (relabeled one).plus (ih next)

theorem activated (h : activate d names lines bindings ret s = .ok f t) : Growth s t 0 0 := by
  unfold activate at h
  cases e : ret.isSome <;> simp only [e,Bool.false_eq_true,if_false,if_true] at h
  · obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj h; exact .refl ..
  obtain ⟨_,_,ok,ret_⟩ := ran h
  obtain ⟨_,rfl⟩ := EStateM.Result.ok.inj ret_
  rw [←Array.foldlM_toList] at ok
  exact labels ok

end ViveProofs.Cost.Inlining
