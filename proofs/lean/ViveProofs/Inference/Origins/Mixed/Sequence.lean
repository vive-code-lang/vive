-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Call

/-! Ordered traversal adds one output unit per input and at most one declaration per used call spelling. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Surface.Rewrite (Paired Ordered)
open Vive.Source (valueCalls)

def UnitStep {α} (g : ModuleGraph) (view : α → Array UnitSource) (add : UnitSource → α → Id (ForInStep α)) :=
  ∀ src cur, ∃ next dst, add src cur = .yield next ∧ view next = (view cur).push dst ∧ Added g src dst

private theorem ordered {view : α → Array UnitSource} (one : UnitStep g view add) (xs : List UnitSource) (s : α) :
    ∃ vs, Ordered (Added g) xs vs ∧ (view (forIn xs s add).run).toList = (view s).toList ++ vs := by
  induction xs generalizing s with
  | nil => exact ⟨[],by simp [Ordered],by simp [Id.run]⟩
  | cons h xs ih =>
    obtain ⟨t,v,eq,push,prop⟩ := one h s
    obtain ⟨vs,more,keep⟩ := ih t
    refine ⟨v::vs,Ordered.cons.mpr ⟨prop,more⟩,?_⟩
    rw [List.forIn_cons,eq]
    change (view (forIn xs t add).run).toList = _
    simp [keep,push]

theorem units {view : α → Array UnitSource} (old : view s = #[]) (one : UnitStep g view add) :
    Paired (Added g) g.modules (view (forIn g.modules s add).run) := by
  rw [←Array.forIn_toList]
  obtain ⟨_,pair,keep⟩ := ordered one g.modules.toList s
  simp only [old,Array.toList_empty,List.nil_append] at keep
  rw [←keep] at pair
  simpa using pair.arrays

def CallStep {α} (g : ModuleGraph) (u : UnitSource) (view : α → Array Decl) (add : String → α → Id (ForInStep α)) :=
  ∀ name st, ∃ t, add name st = .yield t ∧ (view t = view st ∨ ∃ d,
    view t = (view st).push d ∧ d.name.text = name ∧ Synthesized g u d)

private theorem suffix {view : α → Array Decl} (one : CallStep g u view add) (names_ : List String) (s : α) :
    ∃ extra, (view (forIn names_ s add).run).toList = (view s).toList ++ extra ∧
      (extra.map (·.name.text)).Sublist names_ ∧ ∀ d ∈ extra, Synthesized g u d := by
  induction names_ generalizing s with
  | nil => exact ⟨[],by simp [Id.run],by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,eq,new_⟩ := one x s
    obtain ⟨rest,keep,order_,derived⟩ := ih t
    rw [List.forIn_cons,eq]
    change ∃ extra, (view (forIn xs t add).run).toList = _ ∧ _
    rcases new_ with same|⟨d,push,name,src⟩
    · exact ⟨rest,by rw [keep,same],.cons x order_,derived⟩
    · refine ⟨d::rest,by simp [keep,push],?_,List.forall_mem_cons.mpr ⟨src,derived⟩⟩
      rw [List.map_cons,name]
      exact .cons₂ x order_

theorem calls {view : α → Array Decl} (old : view s = u.parsed.declarations) (one : CallStep g u view add)
    (names_ : Std.HashSet String) :
    Added g u {u with parsed := {u.parsed with declarations := view (forIn names_ s add).run}} := by
  rw [Std.HashSet.forIn_eq_forIn_toList]
  obtain ⟨extra,eq,order_,src⟩ := suffix one names_.toList s
  exact ⟨rfl,rfl,extra,old ▸ eq,List.Pairwise.sublist order_ (by simpa using names_.distinct_toList),src⟩

end ViveProofs.Inference.Origins.Mixed
