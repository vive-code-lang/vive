-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve
import Vive.Core.Result
import ViveProofs.Effects.Forward
import ViveProofs.Effects.Generation.Rows
import ViveProofs.Surface.Rewrite.Scopes

namespace ViveProofs.Effects.Symbols
open Vive.Surface Vive.Surface.Resolve

/-- The canonical name of a function depends on the declaring module
    and the root, including when the linker has to encode a member. -/
def canonical (root mod name : String) :=
  ({ root } : Names).canonical mod name false

theorem function_key (names : Names) : names.canonical mod n false = canonical names.root mod n := rfl

theorem root (g : ModuleGraph) : (Names.collect g).root = g.root := rfl

private theorem accumulated {α β : Type} {act : α → β → Id (ForInStep β)} {xs : Array α} {init : β}
    (P : β → Prop) (adds : α → Prop)
    (step : ∀ x prev, ∃ v, act x prev = .yield v ∧ (P v ↔ P prev ∨ adds x)) :
    P (Id.run (forIn xs init act)) ↔ P init ∨ ∃ x ∈ xs, adds x := by
  rw [←Array.forIn_toList]
  simp only [←Array.mem_toList]
  generalize xs.toList = items at *
  induction items generalizing init with
  | nil => simp; rfl
  | cons x xs ih =>
    obtain ⟨v,eq,add⟩ := step x init
    rw [List.forIn_cons,eq]
    change P (Id.run (forIn xs v act)) ↔ _
    rw [ih,add]
    simp [or_assoc]

private abbrev State := MProd (Std.HashMap String Scope) (MProd Bool (Std.HashSet String))

private def Owns (name : String) (modules : Std.HashMap String Scope) :=
  ∃ entry, modules[name]? = some entry ∧ entry.unit.parsed.name.text = name

private theorem inserted (modules : Std.HashMap String Scope) (entry : Scope) (key : String)
    (defn : entry.unit.parsed.name.text = key) :
    Owns name (modules.insert key entry) ↔ Owns name modules ∨ key = name := by
  cases defn
  by_cases h : entry.unit.parsed.name.text = name <;> simp [Owns,Std.HashMap.getElem?_insert,h]

private theorem collected (u : UnitSource) {g : ModuleGraph} (h : u ∈ g.modules) :
    Owns u.parsed.name.text (Names.collect g).modules := by
  refine (accumulated (xs := g.modules) (fun s : State => Owns u.parsed.name.text s.1)
    (fun v => v.parsed.name.text = u.parsed.name.text) ?_).mpr (.inr ⟨u,h,rfl⟩)
  intro item prev
  refine ⟨_,rfl,?_⟩
  apply inserted
  rfl

theorem owner {g : ModuleGraph} (h : u ∈ g.modules) :
    ((Names.collect g).modules.get! u.parsed.name.text).unit.parsed.name.text = u.parsed.name.text := by
  obtain ⟨v,hit,eq⟩ := collected u h
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,hit]
  exact eq

def external (d : Decl) := d.isPublic && (d.value matches .record .. | .resource ..)
def exportsTypes (u : UnitSource) := ∃ d ∈ u.parsed.declarations, external d

private abbrev Local := MProd Bool (MProd (Std.HashMap String Decl) (Std.HashSet String))

theorem qualified (g : ModuleGraph) :
    (Names.collect g).qualifiedTypes ↔ g.modules.size > 1 ∨ ∃ u ∈ g.modules, exportsTypes u := by
  suffices (Names.collect g).qualifiedTypes ↔ (decide (g.modules.size > 1) = true) ∨ ∃ u ∈ g.modules, exportsTypes u by
    simpa using this
  refine accumulated (xs := g.modules) (fun s : State => s.2.1) exportsTypes ?_
  intro u state
  refine ⟨_,rfl,?_⟩
  refine accumulated (xs := u.parsed.declarations) (fun s : Local => s.1) (fun d => external d) ?_
  intro item prev
  obtain ⟨name,vis,val,span,body⟩ := item
  cases val <;> cases vis <;> refine ⟨_,rfl,?_⟩
  all_goals simp [external]

def forwarding (f : FunctionDecl) := f.body matches .forwarding ..

theorem route (f) : forwarding f ↔ ∃ t bs, f.body = .forwarding t bs := by
  unfold forwarding
  cases f.body <;> simp

theorem terminal (f) : Forward.Terminal f ↔ ¬forwarding f := by simp [Forward.Terminal,route]

def outputName (g : ModuleGraph) (u : UnitSource) (d : Decl) :=
  if (Names.collect g).qualifiedTypes then canonical g.root u.parsed.name.text d.name.text else d.name.text

def rename (g : ModuleGraph) (u : UnitSource) (d : Decl) :=
  let ns := Names.collect g
  if ns.qualifiedTypes then declaration ns (ns.modules.get! u.parsed.name.text) d else pure d

def Header (name : String) (d : Decl) (f : FunctionDecl) (out : Decl) :=
  out.name.text = name ∧ out.name.toSite = d.name.toSite ∧ out.isPublic = d.isPublic ∧
    ∃ next, out.value = .function next ∧ next.typeParameters = f.typeParameters ∧
      next.effects = f.effects ∧ forwarding next = forwarding f ∧
        (Generation.InBody f.body ↔ Generation.InBody next.body)

private theorem declared (value : d.value = .function f) (ok : declaration ns own d = .ok out) :
    Header (canonical ns.root own.unit.parsed.name.text d.name.text) d f out := by
  unfold declaration at ok
  dsimp only at ok
  rw [value] at ok
  dsimp only at ok
  cases body : f.body <;> rw [body] at ok
  all_goals
    repeat' first
      | simp only [pure_bind] at ok
      | obtain ⟨_,step,ok⟩ := Vive.Core.Result.bind_ok ok
      | split at ok
      | contradiction
    all_goals
      cases Except.ok.inj ok
      refine ⟨rfl,rfl,rfl,_,rfl,rfl,rfl,by simp [forwarding,body],?_⟩
      simp only [Generation.InBody,body] <;> exact ViveProofs.Surface.Rewrite.block_scope (by assumption)

theorem header {g : ModuleGraph} (u_ : u ∈ g.modules) (value : d.value = .function f)
    (ok : rename g u d = .ok out) : Header (outputName g u d) d f out := by
  unfold rename at ok
  unfold outputName
  dsimp only at ok
  split at ok
  · rename_i qualified
    rw [if_pos qualified]
    have out := declared value ok
    rw [owner u_,root] at out
    exact out
  · rename_i unqualified
    rw [if_neg unqualified]
    cases Except.ok.inj ok
    exact ⟨rfl,rfl,rfl,_,value,rfl,rfl,rfl,Iff.rfl⟩

end ViveProofs.Effects.Symbols
