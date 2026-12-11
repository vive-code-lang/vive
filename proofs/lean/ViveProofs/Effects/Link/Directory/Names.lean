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

def labels (d : Decl) := ((members d).map Token.text, isType d.value)

def mark (k : String) (prev : Option Bool) (entry : Array String × Bool) :=
  entry.1.foldl (fun old name => if name == k then some entry.2 else old) prev

def kind (u : UnitSource) (k : String) :=
  (u.parsed.declarations.map labels).foldl (mark k) none

def declares (u : UnitSource) (k : String) := (kind u k).isSome
def declaresType (u : UnitSource) (k : String) := (kind u k).getD false

private abbrev Table := Std.HashMap String Decl
private abbrev Local := MProd Bool (MProd Table (Std.HashSet String))
private abbrev Global := MProd (Std.HashMap String Scope) (MProd Bool (Std.HashSet String))

def entryKind (k : String) (tab : Table) := tab[k]?.map (fun d => isType d.value)

structure Matches (s : Scope) (u : UnitSource) : Prop where
  unit : s.unit = u
  imports : s.imports = aliases u
  kinds : ∀ k, entryKind k s.declarations = kind u k

theorem Matches.labels (h : Matches s u) (k : String) : s.declarations.contains k = declares u k := by
  simp [declares,←h.kinds,entryKind,Std.HashMap.contains_eq_isSome_getElem?]

theorem Matches.types (h : Matches s u) :
    (fun k => s.declarations[k]?.any (fun d => isType d.value)) = declaresType u := by
  funext k
  simp only [declaresType,←h.kinds,entryKind]
  cases s.declarations[k]? <;> rfl

private theorem inserted (tab : Table) (n k : String) (d) :
    entryKind k (tab.insert n d) = if n == k then some (isType d.value) else entryKind k tab := by
  simp [entryKind,Std.HashMap.getElem?_insert]
  split <;> rfl

private theorem project {act : α → β → Id (ForInStep β)} {xs : Array α}
    (read : β → γ) (step : γ → α → γ)
    (each : ∀ x s, ∃ t, act x s = .yield t ∧ read t = step (read s) x) (init : β) :
    read (Id.run (forIn xs init act)) = xs.foldl step (read init) := by
  rw [←Array.forIn_toList,←Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨next,eq,hit⟩ := each x init
    rw [List.forIn_cons,eq,List.foldl_cons,←hit]
    exact ih next

private theorem selected (u : UnitSource) (k : String) {act : Decl → Local → Id (ForInStep Local)} {q tags}
    (step : ∀ d s, ∃ v, act d s = .yield v ∧ entryKind k v.2.1 = mark k (entryKind k s.2.1) (labels d)) :
    entryKind k (Id.run (forIn u.parsed.declarations (⟨q,{},tags⟩ : Local) act)).2.1 = kind u k := by
  unfold kind
  rw [Array.foldl_map]
  have empty : entryKind k {} = none := by simp [entryKind]
  simpa only [empty] using project (xs := u.parsed.declarations)
    (fun s : Local => entryKind k s.2.1) (fun old d => mark k old (labels d)) step ⟨q,{},tags⟩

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
  all_goals first | (simp [mark,labels,members,inserted]; done) | skip
  all_goals
    simp only [mark,labels,members,Array.foldl_map]
    apply project (entryKind k)
    intro t s
    exact ⟨_,rfl,inserted ..⟩

end ViveProofs.Effects.Link.Directory
