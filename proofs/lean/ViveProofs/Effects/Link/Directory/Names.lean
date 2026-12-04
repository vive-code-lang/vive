-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Graph

/-! A resolver scope records the exact lexical imports and
    member names of its source unit. Projection groups claim
    their individual members. Source bodies and positions
    play no role in either lookup. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

def aliases (u : UnitSource) :=
  u.parsed.imports.foldl (fun m i => m.insert i.alias.text i.path.text) ({} : Std.HashMap String String)

def declares (u : UnitSource) (n : String) :=
  u.parsed.declarations.any fun d => (members d).any fun t => t.text == n

structure Matches (s : Scope) (u : UnitSource) : Prop where
  unit : s.unit = u
  imports : s.imports = aliases u
  labels : ∀ k, s.declarations.contains k = declares u k

private abbrev Table := Std.HashMap String Decl
private abbrev Local := MProd Bool (MProd Table (Std.HashSet String))
private abbrev Global := MProd (Std.HashMap String Scope) (MProd Bool (Std.HashSet String))

private def label (k : String) (d : Decl) := ∃ t ∈ members d, t.text = k

private theorem added (tab : Table) (n k : String) (d) :
    (tab.insert n d).contains k ↔ tab.contains k ∨ n = k := by simp [Std.HashMap.contains_insert,or_comm]

private theorem selected (u : UnitSource) (k : String) {act : Decl → Local → Id (ForInStep Local)} {q tags}
    (step : ∀ d s, ∃ v, act d s = .yield v ∧ (v.2.1.contains k ↔ s.2.1.contains k ∨ label k d)) :
    (Id.run (forIn u.parsed.declarations (⟨q,{},tags⟩ : Local) act)).2.1.contains k = declares u k := by
  rw [Bool.eq_iff_iff]
  have public_ := Symbols.accumulated (xs := u.parsed.declarations) (init := (⟨q,{},tags⟩ : Local))
    (fun s : Local => s.2.1.contains k) (label k) step
  simp only [declares,Array.any_eq_true',beq_iff_eq]
  simpa [label] using public_

def Entries (g : ModuleGraph) (m : Std.HashMap String Scope) :=
  ∀ (k : String) s, m[k]? = some s → s.unit ∈ g.modules ∧ s.unit.parsed.name.text = k ∧ Matches s s.unit

private theorem enter (h : Entries g m) (unit : u ∈ g.modules) (ok : Matches s u) :
    Entries g (m.insert u.parsed.name.text s) := by
  intro k v got
  rw [Std.HashMap.getElem?_insert] at got
  split at got
  · rename_i eq
    cases got
    rw [ok.unit]
    exact ⟨unit,eq_of_beq eq,ok⟩
  exact h _ _ got

private theorem preserve {op : α → σ → Id (ForInStep σ)} {xs : Array α} (p : σ → Prop) (start : p init)
    (step : ∀ x ∈ xs, ∀ prev, p prev → ∃ next, op x prev = .yield next ∧ p next) :
    p (Id.run (forIn xs init op)) := by
  rw [←Array.forIn_toList]
  simp only [←Array.mem_toList] at step
  generalize xs.toList = ys at step ⊢
  induction ys generalizing init with
  | nil => exact start
  | cons x xs ih =>
    obtain ⟨next,eq,ready⟩ := step _ (.head _) _ start
    rw [List.forIn_cons,eq]
    exact ih ready (fun y h => step y (.tail _ h))

theorem entries (g : ModuleGraph) : Entries g (Names.collect g).modules := by
  apply preserve (xs := g.modules) (fun st : Global => Entries g st.1)
  · simp [Entries]
  intro u mem st prior
  refine ⟨_,rfl,?_⟩
  apply enter prior mem
  refine ⟨rfl,rfl,fun k => ?_⟩
  apply selected u k
  rintro ⟨name,vis,val,span,body⟩ prev
  cases val <;> cases vis <;> refine ⟨_,rfl,?_⟩
  all_goals first | (simp [label,members,Std.HashMap.contains_insert,or_comm]; done) | skip
  all_goals
    refine Symbols.accumulated (fun s : Table => s.contains k) (fun t : Token => t.text = k) ?_
    intro t s
    exact ⟨_,rfl,added ..⟩

end ViveProofs.Effects.Link.Directory
