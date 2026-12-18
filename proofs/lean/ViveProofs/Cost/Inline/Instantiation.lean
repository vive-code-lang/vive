-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Schema
import Vive.Core.Check.DeclarationOrder
import Vive.Core.Check.NominalGrowth

/-! When all inputs have well-founded layouts, so does every type assembled using the corresponding parametric nominal headers. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

def Parametric (rs : List Record) (n : String) := ∀ ts, (∀ t ∈ ts, Sized rs t) → Sized rs (.named n ts)

theorem member {xs : List α} {ts : List β} (m : (n,t) ∈ xs.zip ts) : t ∈ ts := by
  induction xs generalizing ts with
  | nil => cases m
  | cons x xs ih =>
    cases ts
    · cases m
    rcases List.mem_cons.mp m with eq | h
    · rw [(Prod.mk.inj eq).2];exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

theorem Header.parametric (h : Header rs n flags) : Parametric rs n :=
  fun ts s => h ts fun _ m=>s _ (member m)

theorem missing (h : findDecl? rs Record.name n = none) : Parametric rs n := fun _ _=>leaf (by simp [stored,h])

def Assigned (rs : List Record) (bs : List (String × Ty)) := ∀ n t, bs.lookup n = some t → Sized rs t

theorem assigned (params : List String) (h : ∀ t ∈ ts, Sized rs t) : Assigned rs (params.zip ts) :=
  fun _ _ hit => h _ (member (lookup hit))

theorem instantiate {rs : List Record} (assign : Assigned rs bs) (t : Ty)
    (valid : ∀ n ∈ Check.recordDeps t, Parametric rs n) : Sized rs (t.subst bs) := by
  induction t using Ty.rec (motive_2 := fun ts => ∀ t ∈ ts, (∀ n ∈ Check.recordDeps t, Parametric rs n) → Sized rs (t.subst bs))
  case nil => contradiction
  case cons a xs ha hs t m h =>
    rcases List.mem_cons.mp m with rfl | hit
    · exact ha h
    exact hs _ hit h
  case var n =>
    rw [Ty.subst]
    cases h : bs.lookup n
    · exact leaf rfl
    exact assign _ _ h
  case named n ts ih =>
    rw [Ty.subst]
    rw [Check.NominalGrowth.appliedDeps] at valid
    apply valid n List.mem_cons_self
    intro u m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    exact ih t h (fun x hx => valid _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t,h,hx⟩)))
  case array _ t ih | arrayPrefix _ t ih | ref t ih | slice t ih =>
    rw [Check.recordDeps,Check.collectDeps,Ty.foldNamed,Ty.foldTerms.eq_def] at valid
    rw [Ty.subst]
    refine unary ?_ (ih valid)
    rfl
  all_goals simp only [Ty.subst];apply leaf;rfl

theorem layouts (all : ∀ name, Parametric rs name) : Layouts rs := by
  intro t
  have shape := instantiate (bs:=[]) (by simp [Assigned]) t (fun n _ => all n)
  simpa only [Ty.subst_empty] using shape

def Supplies (source target : List Record) := ∀ r ∈ source, Parametric target r.name

theorem Supplies.layouts (h : Supplies rs rs) : Layouts rs := by
  apply Inline.layouts
  intro name
  cases lookup_ : findDecl? rs Record.name name
  · exact missing lookup_
  obtain ⟨m,e⟩ := findDecl?_member lookup_
  exact e ▸ h _ m

theorem Layouts.reorder (l : Layouts rs) (same : Check.SameLookup rs ts) : Layouts ts := by
  have eq_ : stored rs = stored ts := by
    funext t
    unfold stored
    rw [same]
  unfold Layouts Sized at l ⊢
  rwa [←eq_]

end ViveProofs.Cost.Inline
