-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Projections
import ViveProofs.Effects.Visibility

/-! Expanding a projection group preserves ordinary declarations. -/
namespace ViveProofs.Effects.Visibility
open Vive.Surface
open Vive.Core.Result (bind_ok)

theorem retaining {α β : Type} {step : α → β → Except String (ForInStep β)}
    {xs : Array α} {first last : β} (p : β → Prop) (adds : α → Prop)
    (ran : forIn xs first step = .ok last)
    (h : ∀ item before after, step item before = .ok after →
      ∃ next, after = .yield next ∧ (p before ∨ adds item → p next))
    (req : p first ∨ ∃ x ∈ xs, adds x) : p last := by
  rw [←Array.forIn_toList] at ran
  simp only [←Array.mem_toList] at req
  generalize xs.toList = ys at *
  induction ys generalizing first with
  | nil => cases Except.ok.inj ran; simpa using req
  | cons i xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨out,act,ran⟩ := bind_ok ran
    obtain ⟨s,rfl,updates⟩ := h _ _ _ act
    apply ih ran
    rcases req with put | ⟨x,hx,put⟩
    · exact .inl (updates (.inl put))
    rcases List.mem_cons.mp hx with rfl | later
    · exact .inl (updates (.inr put))
    · exact .inr ⟨x,later,put⟩

private theorem retained (ok : Operations.expandProjections path m provider opts = .ok out)
    (decl : d ∈ m.declarations) (fn : d.value = .function f) :
    m.name = out.name ∧ d ∈ out.declarations := by
  unfold Operations.expandProjections at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,build,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    refine ⟨rfl, retaining (d ∈ ·) (· = d) build ?_ (.inr ⟨d,decl,rfl⟩)⟩
    intro x before result ok
    split at ok
    · rename_i names ty h
      obtain ⟨next,each,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      refine ⟨next,rfl,fun prior => ?_⟩
      rcases prior with mem | same
      · refine retaining (d ∈ ·) (fun _ => False) each ?_ (.inl mem)
        intro n xs result ok
        split at ok
        · obtain ⟨_,_,ok⟩ := bind_ok ok
          split at ok
          · split at ok
            · cases Except.ok.inj ok
              exact ⟨_,rfl,fun prior => Array.mem_push_of_mem _ (prior.resolve_right id)⟩
            · cases ok
          · cases ok
        · cases ok
      · cases same; rw [fn] at h; cases h
    · cases Except.ok.inj ok
      exact ⟨_,rfl,fun prior => Array.mem_push.mpr (prior.imp_right Eq.symm)⟩
  · cases Except.ok.inj ok; exact ⟨rfl,decl⟩

private theorem maps (f : α → Except String β) (xs : List α) (ys : List β)
    (ok : xs.mapM f = .ok ys) (mem : x ∈ xs) : ∃ y ∈ ys, f x = .ok y := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,head,ok⟩ := bind_ok ok
    obtain ⟨rest,tail,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨y,List.mem_cons_self,head⟩
    · obtain ⟨item,hi,h⟩ := ih _ tail mem
      exact ⟨item,List.mem_cons_of_mem _ hi,h⟩

def expand (provider : Option Provider.Catalog) (opts : Operations.Options) (u : UnitSource) :
    Except String UnitSource := do
  return {u with parsed := ← Operations.expandProjections u.label u.parsed provider opts}

/-- An ordinary public function identified by its own module and name. -/
def Authored (g : ModuleGraph) (name : String) :=
  ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, ∃ f, d.value = .function f ∧ d.isPublic ∧
    (Resolve.Names.collect g).canonical u.parsed.name.text d.name.text false = name

theorem survives (origin : Authored g n) (done : g.modules.mapM (expand provider opts) = .ok units) :
    Public {g with modules := units} n := by
  have mapped : g.modules.toList.mapM (expand provider opts) = .ok units.toList := by
    rw [← Array.toList_mapM,done]; rfl
  obtain ⟨u,hu,d,hd,f,fn,vis,symbol⟩ := origin
  obtain ⟨v,hv,unit⟩ := maps _ _ _ mapped (Array.mem_toList.mpr hu)
  obtain ⟨body,ok,unit⟩ := bind_ok unit
  cases Except.ok.inj unit
  obtain ⟨name,mem⟩ := retained ok hd fn
  refine ⟨{u with parsed := body},Array.mem_toList.mp hv,d,mem,vis,d.name,?_,?_⟩
  · simp [Resolve.members,fn]
  · simp only [fn,Resolve.isType,←name]
    exact symbol

end ViveProofs.Effects.Visibility
