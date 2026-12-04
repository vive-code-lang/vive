-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Projections
import ViveProofs.Effects.Visibility
import ViveProofs.Surface.Rewrite.Arrays

/-! Expanding a projection group preserves ordinary declarations. -/
namespace ViveProofs.Effects.Visibility
open Vive.Surface
open Vive.Core.Result (bind_ok)

theorem retaining_mem {α β : Type} {step : α → β → Except String (ForInStep β)}
    {xs : Array α} {first last : β} (p : β → Prop) (adds : α → Prop)
    (ran : forIn xs first step = .ok last)
    (h : ∀ item ∈ xs, ∀ before after, step item before = .ok after →
      ∃ next, after = .yield next ∧ (p before ∨ adds item → p next))
    (req : p first ∨ ∃ x ∈ xs, adds x) : p last := by
  rw [←Array.forIn_toList] at ran
  simp only [←Array.mem_toList] at h req
  generalize xs.toList = ys at *
  induction ys generalizing first with
  | nil => cases Except.ok.inj ran; simpa using req
  | cons i xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨out,act,ran⟩ := bind_ok ran
    obtain ⟨s,rfl,updates⟩ := h i (.head _) _ _ act
    apply ih ran (fun x mem => h x (.tail _ mem))
    rcases req with put | ⟨x,hx,put⟩
    · exact .inl (updates (.inl put))
    rcases List.mem_cons.mp hx with rfl | later
    · exact .inl (updates (.inr put))
    · exact .inr ⟨x,later,put⟩

theorem retaining {α β : Type} {step : α → β → Except String (ForInStep β)}
    {xs : Array α} {first last : β} (p : β → Prop) (adds : α → Prop)
    (ran : forIn xs first step = .ok last)
    (h : ∀ item before after, step item before = .ok after →
      ∃ next, after = .yield next ∧ (p before ∨ adds item → p next))
    (req : p first ∨ ∃ x ∈ xs, adds x) : p last :=
  retaining_mem p adds ran (fun item _ => h item) req

def Unprojected (d : Decl) := ∀ members ty, d.value ≠ .projection members ty

private theorem retained (ok : Operations.expandProjections path m provider opts = .ok out)
    (decl : d ∈ m.declarations) (fn : Unprojected d) :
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
      · cases same; exact (fn _ _ h).elim
    · cases Except.ok.inj ok
      exact ⟨_,rfl,fun prior => Array.mem_push.mpr (prior.imp_right Eq.symm)⟩
  · cases Except.ok.inj ok; exact ⟨rfl,decl⟩

/-- A generated getter belongs to the projection member at its own
    name token. Projection groups have no authored effect annotation. -/
def Getter (decl out : Decl) :=
  ∃ names ty f, decl.value = .projection names ty ∧ out.name ∈ names ∧
    out.value = .function f ∧ f.effects = none

def Derived (m : ParsedModule) (r : Decl) := r ∈ m.declarations ∨ ∃ d ∈ m.declarations, Getter d r

/-- The getter's single parameter is a synthetic receiver located at
    the written projection member. -/
def Receiver (decl out : Decl) :=
  ∃ names ty p, decl.value = .projection names ty ∧ out.name ∈ names ∧
    out.value = .function {params := #[p],result := some ty} ∧ p.name.toSite = out.name.toSite

def Emitted (m : ParsedModule) (r : Decl) := r ∈ m.declarations ∨ ∃ d ∈ m.declarations, Receiver d r

theorem Emitted.derived (h : Emitted m r) : Derived m r := by
  rcases h with mem|⟨d,mem,_,_,_,type_,name,val,_⟩
  · exact .inl mem
  · exact .inr ⟨d,mem,_,_,_,type_,name,val,rfl⟩

theorem emitted (ok : Operations.expandProjections path m provider opts = .ok out) :
    out.name = m.name ∧ ∀ d ∈ out.declarations, Emitted m d := by
  unfold Operations.expandProjections at ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨_,build,ok⟩ := bind_ok ok
    cases Except.ok.inj ok
    let P := fun ds : Array Decl => ∀ d ∈ ds, Emitted m d
    have push {xs d} (hs : P xs) (h : Emitted m d) : P (xs.push d) := by
      intro e mem
      rcases Array.mem_push.mp mem with old|rfl
      · exact hs _ old
      · exact h
    refine ⟨rfl, retaining_mem P (fun _ => False) build ?_ (.inl (by simp [P]))⟩
    intro x hit before result ok
    split at ok
    · rename_i names ty value
      obtain ⟨next,each,ok⟩ := bind_ok ok
      cases Except.ok.inj ok
      refine ⟨next,rfl,fun prior => ?_⟩
      refine retaining_mem P (fun _ => False) each ?_ (.inl (prior.resolve_right id))
      intro n mem xs result ok
      split at ok
      · obtain ⟨_,_,ok⟩ := bind_ok ok
        split at ok
        · split at ok
          · rename_i p projection
            have site : p.name.toSite = n.toSite := by
              obtain ⟨_,_,projection⟩ := bind_ok projection
              repeat' first
                | (cases Except.ok.inj projection; rfl)
                | obtain ⟨_,_,projection⟩ := bind_ok projection
                | split at projection
                | contradiction
            cases Except.ok.inj ok
            exact ⟨_,rfl,fun a => push (a.resolve_right id) (.inr ⟨x,hit,_,_,p,value,mem,rfl,site⟩)⟩
          · cases ok
        · cases ok
      · cases ok
    · cases Except.ok.inj ok
      exact ⟨_,rfl,fun prior => push (prior.resolve_right id) (.inl hit)⟩
  · cases Except.ok.inj ok
    exact ⟨rfl,fun _ mem => .inl mem⟩

def expand (provider : Option Provider.Catalog) (opts : Operations.Options) (u : UnitSource) :
    Except String UnitSource := do
  return {u with parsed := ← Operations.expandProjections u.label u.parsed provider opts}

abbrev Expansion (src : ModuleGraph) (units : Array UnitSource) (provider : Option Provider.Catalog) (opts : Operations.Options) :=
  src.modules.mapM (expand provider opts) = .ok units

structure Expands (u v : UnitSource) : Prop where
  path : v.label = u.label
  name : v.parsed.name = u.parsed.name
  kept : ∀ d ∈ u.parsed.declarations, Unprojected d → d ∈ v.parsed.declarations
  source : ∀ d ∈ v.parsed.declarations, Derived u.parsed d

theorem expands_unit (ok : expand provider opts u = .ok v) : Expands u v := by
  obtain ⟨m,done,eq⟩ := bind_ok ok
  cases Except.ok.inj eq
  obtain ⟨name,input⟩ := emitted done
  exact ⟨rfl,name,fun d mem fn => (retained done mem fn).2,fun d mem => (input d mem).derived⟩

theorem Expansion.kept (run : Expansion g units provider opts) (u_ : u ∈ g.modules) :
    ∃ v ∈ units, Expands u v := by
  obtain ⟨v,mem,ok⟩ := ((ViveProofs.Surface.Rewrite.mapM_ok ..).mp run).mem_left u_
  exact ⟨v,mem,expands_unit ok⟩

theorem Expansion.source (run : Expansion g units provider opts) (v_ : v ∈ units) :
    ∃ u ∈ g.modules, Expands u v := by
  obtain ⟨u,mem,ok⟩ := ((ViveProofs.Surface.Rewrite.mapM_ok ..).mp run).mem_right v_
  exact ⟨u,mem,expands_unit ok⟩

/-- An ordinary public function identified by its own module and name. -/
def Authored (g : ModuleGraph) (name : String) :=
  ∃ u ∈ g.modules, ∃ d ∈ u.parsed.declarations, ∃ f, d.value = .function f ∧ d.isPublic ∧
    (Resolve.Names.collect g).canonical u.parsed.name.text d.name.text false = name

theorem survives (origin : Authored g n) (done : g.modules.mapM (expand provider opts) = .ok units) :
    Public {g with modules := units} n := by
  obtain ⟨u,hu,d,hd,f,fn,vis,symbol⟩ := origin
  obtain ⟨v,mem,expanded⟩ := Expansion.kept done hu
  refine ⟨v,mem,d,expanded.kept _ hd (by simp [Unprojected,fn]),vis,d.name,?_,?_⟩
  · simp [Resolve.members,fn]
  · simp only [fn,Resolve.isType,expanded.name]
    exact symbol

end ViveProofs.Effects.Visibility
