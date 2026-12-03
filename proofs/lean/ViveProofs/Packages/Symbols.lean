-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Dependencies

/-! String-valued obligations identify method providers and host grants.
    Their meaning follows the declarations from which the planner collects
    dependencies, independently of the worklist's order. -/
namespace ViveProofs.Packages
open Vive.Core
open Vive.Compiler.Package.Dependencies (Row names)
open Dependencies (Inherits strings)

structure Symbols (σ : Type) where
  name : σ → String
  calls : σ → String → Prop
  offers : σ → String → Prop

namespace Symbols
variable (s : Symbols σ)

def Describes (w : σ) (r : Row (List String)) :=
  r.name = s.name w ∧ (∀ c, c ∈ r.calls ↔ s.calls w c) ∧ (∀ k, k ∈ r.value ↔ s.offers w k)

def From (ws : List σ) (src dst : String) := ∃ w ∈ ws, s.name w = src ∧ s.calls w dst

/-- Chosen origin at a symbol. The sparse table stores only workers that
    introduce at least one name. -/
noncomputable def pick (ws : List σ) (n : String) := by
  classical
  exact ws.reverse.find? (fun w => decide (s.name w = n ∧ ∃ k, s.offers w k))

def Offers (ws : List σ) (k n : String) := ∃ w, s.pick ws n = some w ∧ s.offers w k

def Requires (ws : List σ) (n k : String) := Inherits (s.From ws) (s.Offers ws k) n

theorem pick_origin {s : Symbols σ} (pick : s.pick ws n = some w) : w ∈ ws ∧ s.name w = n := by
  classical
  unfold Symbols.pick at pick
  have hit := List.find?_some pick
  simp only [decide_eq_true_eq] at hit
  exact ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some pick), hit.1⟩

/-- A sparse symbol table with consistent rows exposes exactly the
    direct obligations introduced at the given name. -/
theorem offers_iff (agree : ∀ x ∈ ws, ∀ y ∈ ws, s.name x = s.name y → s.offers x k → s.offers y k) :
    s.Offers ws k n ↔ ∃ x ∈ ws, s.name x = n ∧ s.offers x k := by
  constructor
  · rintro ⟨x,read,m⟩
    obtain ⟨seen,name⟩ := pick_origin read
    exact ⟨x,seen,name,m⟩
  · rintro ⟨x,seen,key,offer⟩
    cases found : s.pick ws n with
    | none =>
      classical
      unfold pick at found
      have no := List.find?_eq_none.mp found x (List.mem_reverse.mpr seen)
      simp [key] at no
      exact (no _ offer).elim
    | some y =>
      obtain ⟨seen',name⟩ := pick_origin found
      exact ⟨y,found,agree _ seen _ seen' (key.trans name.symm) offer⟩

/-- Every inherited symbol has a direct source in the input. -/
theorem Requires.origin {s : Symbols σ} (h : s.Requires ws n k) : ∃ w ∈ ws, s.offers w k := by
  unfold Requires at h
  induction h with
  | own hit =>
    obtain ⟨w,stored,gave⟩ := hit
    exact ⟨w,(pick_origin stored).1,gave⟩
  | call _ _ ih => exact ih

variable {s} {ws : List σ} {describe : σ → Result (Row (List String))}

private theorem edges (good : ∀ w ∈ ws, ∀ r, describe w = .ok r → s.Describes w r)
    (made : ws.mapM describe = .ok rs) : Dependencies.Depends rs n c ↔ s.From ws n c := by
  constructor
  · rintro ⟨r,inside,name,call⟩
    obtain ⟨w,m,got⟩ := (mapM_iff made).mp inside
    obtain ⟨identity,uses,_⟩ := good w m r got
    exact ⟨w,m,identity.symm.trans name,(uses c).mp call⟩
  · rintro ⟨w,inside,name,call⟩
    obtain ⟨r,got⟩ := mapM_exists.mp ⟨_,made⟩ w inside
    obtain ⟨identity,uses,_⟩ := good w inside r got
    exact ⟨r,(mapM_iff made).mpr ⟨w,inside,got⟩,identity.trans name,(uses c).mpr call⟩

private theorem supplies (good : ∀ w ∈ ws, ∀ r, describe w = .ok r → s.Describes w r)
    (made : ws.mapM describe = .ok rs) : k ∈ Dependencies.seed names rs n ↔ s.Offers ws k n := by
  classical
  induction ws using fromLast generalizing rs with
  | nil => cases made; simp [Dependencies.seed,names,Offers,pick]
  | append_singleton ws w ih =>
    rw [List.mapM_append,List.mapM_cons] at made
    obtain ⟨rs,run,more⟩ := Result.bind_ok made
    obtain ⟨_,next,done⟩ := Result.bind_ok more
    obtain ⟨r,get,finish⟩ := Result.bind_ok next
    cases finish
    cases done
    have prev := ih (fun v m => good v (List.mem_append_left _ m)) run
    obtain ⟨identity,_,value⟩ := good w (by simp) r get
    have active : r.value ≠ [] ↔ ∃ k, s.offers w k := by
      simp only [←value]
      exact ⟨List.exists_mem_of_ne_nil _,fun ⟨l,m⟩ => List.ne_nil_of_mem m⟩
    simp only [Dependencies.seed,List.foldl_append,List.foldl_cons,List.foldl_nil,names,
      Bool.not_true,Bool.or_false,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,identity,active,
      Offers,pick,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.find?_cons]
    by_cases here : s.name w = n ∧ ∃ k, s.offers w k
    · simp [here,value]
    · simp only [here,decide_false,↓reduceIte]
      simpa [Dependencies.seed,names,Offers,pick] using prev

theorem analyze {s : Symbols σ} (good : ∀ w ∈ ws, ∀ r, describe w = .ok r → s.Describes w r)
    (ran : names.analyzeM ws describe = .ok table) : k ∈ table.getD n [] ↔ s.Requires ws n k := by
  obtain ⟨rs,made,exact_⟩ := strings.analyzeM ran
  apply (exact_ k n).trans
  exact Inherits.congr (fun _ _ => edges good made) (fun _ => supplies good made)

end Symbols
end ViveProofs.Packages
