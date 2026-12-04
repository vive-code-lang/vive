-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Cycles
import ViveProofs.Surface.Layout.Order.Frontend
import ViveProofs.Effects.Link.Separate

/-! Distinct source declarations give disjoint record, sum and resource
    keys in the environment assembled before checking bodies. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

open ViveProofs.Effects
open Environment.Declarations (Value Group value group groups erase populate)

inductive Kind where
  | product
  | variant
  | resource

def stored (mode : Kind) (e : TypeEnv) (n : String) :=
  match mode with
  | .product => n ∈ e.records
  | .variant => n ∈ e.sums
  | .resource => n ∈ e.resources

def key : Kind → Value → Option String
  | .product, .record n _ | .variant, .sum n _ | .resource, .resource n _ => some n
  | _, _ => none

def Origin (mode : Kind) (us : Array (String × ParsedModule)) (n : String) :=
  ∃ u ∈ us, ∃ d ∈ u.2.declarations, (value d).bind (key mode) = some n

private theorem add (mode : Kind) (e : TypeEnv) (v : Value) (n : String) :
    stored mode (Environment.Declarations.declare e v) n ↔ stored mode e n ∨ key mode v = some n := by
  cases mode <;> cases v <;> simp [stored,Environment.Declarations.declare,key,or_comm]

private theorem set_ (mode : Kind) (e : TypeEnv) (v : Value) (n : String) :
    stored mode (Environment.Declarations.install e v) n ↔ stored mode e n ∨ mode ≠ .resource ∧ key mode v = some n := by
  cases mode <;> cases v <;> simp [stored,Environment.Declarations.install,key,or_comm]

private theorem word (mode : Kind) (e : TypeEnv) (name n : String) :
    stored mode (Environment.Declarations.word e name) n ↔ stored mode e n ∨ False := by
  unfold Environment.Declarations.word
  split <;> cases mode <;> simp [stored]

private theorem entries {f : TypeEnv → α → TypeEnv} {p : α → Prop}
    (single : ∀ a x, stored kind (f a x) n ↔ stored kind a n ∨ p x) (xs : List α) (a : TypeEnv) :
    stored kind (xs.foldl f a) n ↔ stored kind a n ∨ ∃ x ∈ xs, p x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,single];simp [or_assoc]

private def Includes (k : Kind) (n : String) (g : Group) := ∃ v ∈ g.values, key k v = some n

private theorem announced (kind n e g) :
    stored kind (Environment.Declarations.announce e g) n ↔ stored kind e n ∨ Includes kind n g :=
  entries (fun s v => add kind s v n) _ e

private theorem filled (kind n e g) :
    stored kind (Environment.Declarations.fill e g) n ↔ stored kind e n ∨ kind ≠ .resource ∧ Includes kind n g := by
  unfold Environment.Declarations.fill
  rw [entries (fun s v => set_ kind s v n),entries (fun s v => word kind s v n)]
  cases kind <;> simp [Includes]

private theorem origin : (∃ g ∈ groups us, Includes kind n g) ↔ Origin kind us n := by
  constructor
  · rintro ⟨g,gu,v,mem,found⟩
    obtain ⟨u,here,rfl⟩ := List.mem_map.mp gu
    obtain ⟨d,src,eq⟩ := List.mem_filterMap.mp mem
    exact ⟨u,Array.mem_toList.mp here,d,Array.mem_toList.mp src,by rw [eq]; exact found⟩
  · rintro ⟨u,here,d,src,label⟩
    obtain ⟨v,eq,found⟩ := Option.bind_eq_some.mp label
    exact ⟨group u,List.mem_map.mpr ⟨u,Array.mem_toList.mpr here,rfl⟩,v,
      List.mem_filterMap.mpr ⟨d,Array.mem_toList.mpr src,eq⟩,found⟩

theorem supplied_keys (mode n) :
    stored mode (populate imports (groups units)) n ↔ stored mode imports n ∨ Origin mode units n := by
  rw [populate,entries (filled mode n),entries (announced mode n),←origin]
  cases mode <;> simp [stored,erase,or_assoc]

private theorem typed (tag : (value d).bind (key mode) = some n) :
    d.name.text = n ∧ match mode with
      | .product => ∃ fs, d.value = .record fs
      | .variant => ∃ vs, d.value = .sum vs
      | .resource => ∃ r, d.value = .resource r := by
  cases mode <;> cases eq : d.value <;> simp [value,key,eq] at tag ⊢ <;> exact tag

theorem exclusive (h : Link.DistinctNames (Link.linkedNames us)) (p : Origin x us n) (q : Origin y us n) : x = y := by
  obtain ⟨u,mem,d,found,rec_⟩ := p
  obtain ⟨v,seen,t,here,sum⟩ := q
  obtain ⟨label,left⟩ := typed rec_
  obtain ⟨name,right⟩ := typed sum
  have same := Link.same_decl h mem found seen here (label.trans name.symm)
  subst t
  cases x <;> cases y <;> first | rfl | (
    obtain ⟨_,a⟩ := left
    obtain ⟨_,b⟩ := right
    cases a.symm.trans b)

theorem apart (h : Link.DistinctNames (Link.linkedNames us)) (x : Origin .product us n) (y : Origin .variant us n) :
    False := by cases exclusive h x y

theorem distinct_iff : Distinct e ↔ ∀ k, k ∈ e.records → k ∉ e.sums := by
  unfold Distinct names List.Nodup
  rw [List.pairwise_append]
  have left : e.records.keys.Nodup := by simpa [List.Nodup] using Std.HashMap.distinct_keys (m := e.records)
  have right : e.sums.keys.Nodup := by simpa [List.Nodup] using Std.HashMap.distinct_keys (m := e.sums)
  constructor
  · rintro ⟨_,_,separate⟩ k hk h'
    exact separate k (Std.HashMap.mem_keys.mpr hk) k (Std.HashMap.mem_keys.mpr h') rfl
  · intro sep
    exact ⟨left,right,fun x mem y hit eq => sep y (eq ▸ Std.HashMap.mem_keys.mp mem) (Std.HashMap.mem_keys.mp hit)⟩

theorem linked_distinct (units : Link.DistinctNames (Link.linkedNames us)) (empty : imports.records = {} ∧ imports.sums = {}) :
    Distinct (populate imports (groups us)) := by
  apply distinct_iff.mpr
  intro k rec_ sum
  have rec' := (supplied_keys .product k).mp rec_
  have sum' := (supplied_keys .variant k).mp sum
  simp [stored,empty.1,empty.2] at rec' sum'
  exact apart units rec' sum'

/-- A by-value aggregate and a resource carry distinct nominal keys. -/
def SeparateResources (e : TypeEnv) := ∀ k, Vertex e k → k ∉ e.resources

theorem linked_resources (units : Link.DistinctNames (Link.linkedNames us))
    (empty : imports.records = {} ∧ imports.sums = {} ∧ imports.resources = {}) :
    SeparateResources (populate imports (groups us)) := by
  rintro k key_ res
  have one (mode) (seen : stored mode (populate imports (groups us)) k) : Origin mode us k := by
    rcases (supplied_keys mode k).mp seen with prior|here
    · cases mode <;> simp [stored,empty.1,empty.2.1,empty.2.2] at prior
    · exact here
  have owns := one .resource res
  rcases key_ with r|s
  · cases exclusive units (one .product r) owns
  · cases exclusive units (one .variant s) owns

theorem pipeline_distinct (run : Pipeline.checkUnits us imports provider pub ext one refusal params = .ok out)
    (units : Link.DistinctNames (Link.linkedNames us)) (empty : imports.records = {} ∧ imports.sums = {}) :
    Distinct out.checked.types := by
  change Distinct (valueTypes out.checked.types)
  rw [pipeline_values run]
  exact linked_distinct units empty

theorem linked_names (docs : Link.Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Link.DistinctNames (Link.linkedNames front.linked.units) := by
  obtain ⟨expanded,linked,exp,join,_,units,_⟩ := prepared_units run ordinary
  rw [units,Link.linked_keys join]
  exact (docs.expanded exp).keys

theorem documented_distinct (docs : Link.Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Distinct front.checked.types := by
  obtain ⟨_,_,checked⟩ := (invocation run ordinary).run
  exact pipeline_distinct checked (linked_names docs run ordinary) ⟨rfl,rfl⟩

theorem documented_resources (docs : Link.Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : SeparateResources front.checked.types := by
  obtain ⟨_,_,checked⟩ := (invocation run ordinary).run
  change SeparateResources (valueTypes front.toPipeline.checked.types)
  rw [pipeline_values checked]
  exact linked_resources (linked_names docs run ordinary) ⟨rfl,rfl,rfl⟩

theorem documented_ordered (docs : Link.Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : Ordered front.checked.types front.checked.types.layouts :=
  ordered (frontend_cache run ordinary) (documented_distinct docs run ordinary)

theorem restored_distinct (load : ModuleGraph.restore c docs = .ok graph)
    (run : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Distinct front.checked.types := documented_distinct (Link.restored_documents load) run ordinary

/-- The actual linked type cache has a topological construction, covers
    exactly the live and unused aggregates, and has no by-value cycle. -/
theorem restored_ordered (load : ModuleGraph.restore c docs = .ok graph)
    (run : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Ordered front.checked.types front.checked.types.layouts :=
  ordered (frontend_cache run ordinary) (restored_distinct load run ordinary)

end ViveProofs.Surface.Layout.Order
