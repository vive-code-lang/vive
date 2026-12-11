-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable
import Vive.Compiler.Package.Recipes
import ViveProofs.Packages.Enumeration

/-! VC-017. Collection of a translation unit follows calls in its opened
    bodies, including resident callbacks. A separately compiled dependency
    contributes its signature unless the optimizer selects a local copy. -/
namespace ViveProofs.Packages.Contents
open Vive.Core Vive.Compiler.Package Vive.Analysis.Reachable

abbrev Names := Std.HashSet String

def effect (item : Part) := item.effects.map fun summary => (item.name,summary)

def imports (item : Part) := match item.access with
  | .signature _ => []
  | .definition copy selected => selected ++ if copy then [item.name] else []

def Contact (item : Part) (n : String) := ∃ watch, item.access = .signature watch ∧ item.name = n

def Read (item : Part) (n : String) : Prop := match item.access with
  | .signature watch => watch = true ∧ n = item.name
  | .definition _ included => n = item.name ∨ n ∈ included

structure FromRows (base : Names) (items : List Part) (out : UnitContent) : Prop where
  tables : out.tables = items.reverse.filterMap Part.initializer?
  bodies : out.bodies.toList = items.map Part.body
  effects : out.effects = items.reverse.filterMap effect
  included : out.imports = items.reverse.flatMap imports
  contacts : ∀ n, n ∈ out.contacts ↔ ∃ row ∈ items, Contact row n
  reads : ∀ n, n ∈ out.reads ↔ n ∈ base ∨ ∃ row ∈ items, Read row n

private theorem later (p : Part → Prop) (part : Part) (xs : List Part) :
    (∃ x ∈ xs ++ [part], p x) ↔ p part ∨ ∃ x ∈ xs, p x := by
  simp [or_and_right,exists_or,or_comm]

theorem FromRows.add (h : FromRows base items out) (part : Part) :
    FromRows base (items ++ [part]) (out.add part) := by
  constructor
  · cases e : part.access <;> cases t : part.initializer? <;>
      simp [UnitContent.add,e,t,h.tables]
  · cases e : part.access <;> simp [UnitContent.add,e,h.bodies]
  · cases e : part.access <;> cases summary : part.effects <;>
      simp [UnitContent.add,e,summary,h.effects,effect]
  · cases e : part.access with
    | signature => simp [UnitContent.add,e,h.included,imports]
    | definition copy _ => cases copy <;> simp [UnitContent.add,e,h.included,imports]
  · intro n
    rw [later]
    cases e : part.access <;> simp [UnitContent.add,e,h.contacts,Contact,Std.HashSet.mem_insert]
  · intro n
    rw [later]
    cases e : part.access with
    | signature watch => cases watch <;>
        simp [UnitContent.add,e,h.reads,Read,Std.HashSet.mem_insert,or_left_comm,eq_comm (a := part.name)]
    | definition =>
      simp [UnitContent.add,e,h.reads,Read,Std.HashSet.mem_insertMany_list,Std.HashSet.mem_insert,
        or_assoc,or_comm,or_left_comm,eq_comm (a := part.name)]

theorem collected (items : List Part) (base : Names) :
    FromRows base items (items.foldl UnitContent.add {reads := base}) := by
  induction items using fromLast with
  | nil => constructor <;> simp
  | append_singleton xs x ih => simpa using ih.add x

def Cut (l : Placement) (o : RecipeOptions) (copies : Names) (root n : String) :=
  n ≠ root ∧ n ∈ l.boundaries ∧ (n ∉ copies ∨ o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]!)

def included (l : Placement) (o : RecipeOptions) (root : String) (q : CheckedProc) :=
  if o.optimize && o.debugDirs?.isNone then
    Optimizer.ImportBody.atCalls l.importSources q (o.external l.workers.byName[root]!.decl.origin)
      (if l.convention.hostOnly then literalWorker? else fun _ => none)
  else (q,[])

def localBody (l : Placement) (o : RecipeOptions) (root n : String) := (included l o root l.workers.byName[n]!).1

def Child (l : Placement) (o : RecipeOptions) (copies : Names) (root n k : String) :=
  ¬ Cut l o copies root n ∧ k ∈ l.dependencies (localBody l o root n)

inductive Needed (l : Placement) (o : RecipeOptions) (copies : Names) (root : String) : String → Prop
  | root : Needed l o copies root root
  | call : Needed l o copies root n → Child l o copies root n k → Needed l o copies root k

variable {l : Placement} {o : RecipeOptions} {copies : Names} {root n k : String}

private theorem cut_iff : (n != root && l.boundaries.contains n && (!copies.contains n || o.external l.workers.byName[root]!.decl.origin l.workers.byName[n]!)) ↔ Cut l o copies root n := by
  simp [Cut,Std.HashSet.mem_iff_contains,and_assoc]

theorem name : (l.part o copies root n).name = n := by
  unfold Placement.part Placement.partFrom Placement.definition
  dsimp only
  split <;> rfl

theorem contact : Contact (l.part o copies root n) k ↔ Cut l o copies root n ∧ n = k := by
  by_cases h : Cut l o copies root n <;> simp only [Placement.part,Placement.partFrom,cut_iff,h,↓reduceIte] <;> simp [Contact]

theorem signature (h : Cut l o copies root n) : (l.part o copies root n).body = (l.facts.read n).body := by
  simp only [Placement.part,Placement.partFrom,cut_iff,h,↓reduceIte]

theorem opened (h : ¬Cut l o copies root n) : (l.part o copies root n).body = Body.pack (localBody l o root n) := by
  simp only [Placement.part,Placement.partFrom,cut_iff,h,↓reduceIte]
  rfl

theorem targets : k ∈ (l.part o copies root n).targets ↔ Child l o copies root n k := by
  by_cases h : Cut l o copies root n <;> simp only [Placement.part,Placement.partFrom,cut_iff,Child,h,↓reduceIte]
  · simp
  · simp only [not_false_eq_true,true_and]; rfl

private def targetsOf (l : Placement) (o : RecipeOptions) (copies : Names) (root n : String) : Result (List String) :=
  .ok (l.part o copies root n).targets

theorem needed_iff : Reach [root] (targetsOf l o copies root) n ↔ Needed l o copies root n := by
  constructor
  · intro h
    induction h with
    | root hit => cases List.mem_singleton.mp hit; exact .root
    | step _ read child ih => cases Except.ok.inj read; exact .call ih (targets.mp child)
  · intro h
    induction h with
    | root => exact .root (by simp)
    | call _ edge ih => exact .step ih rfl (targets.mpr edge)

private theorem index [Inhabited α] (byName : Std.HashMap String α) (n : String) :
    byName[n]! ∈ default :: byName.toList.map Prod.snd := by
  rw [Std.HashMap.getElem!_eq_get!_getElem?]
  cases hit : byName[n]? with
  | none => exact List.mem_cons_self
  | some q =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(n,q),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,rfl⟩)

/-- A traversal succeeds if each inspected table entry bounds the
    children it can contribute. The edge filter can depend on the root. -/
theorem bounded [Inhabited α] (byName : Std.HashMap String α) (edges : α → List String)
    (roots : List String) (next : String → List String) (sub : ∀ n, next n ⊆ edges byName[n]!) :
    ∃ order, reachableFromRoots roots (fun n => .ok (next n)) = .ok order := by
  let bodies := default :: byName.toList.map Prod.snd
  apply admits_iff_finite_solution.mpr
  refine ⟨roots ++ bodies.flatMap edges,fun _ m => List.mem_append_left _ m,fun n _ => ⟨_,rfl,fun k hit => ?_⟩⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,index byName n,sub n hit⟩)

theorem finishes (l : Placement) (o : RecipeOptions) (copies : Names) (reads : ImportReads) (root : String) :
    ∃ out, l.gather o copies reads root = .ok out := by
  obtain ⟨_,run⟩ := bounded l.workers.byName (fun q => l.dependencies (included l o root q).1)
    [root] (fun n => (l.part o copies root n).targets) (fun _ _ m => (targets.mp m).2)
  obtain ⟨out,ok,_⟩ := foldFromRoots_of_order (inspect := l.part o copies root) (getCalls := fun p => .ok p.targets)
    (add := UnitContent.add) (start := {reads := reads.bodies}) run
  exact ⟨out,ok⟩

structure Closure (l : Placement) (o : RecipeOptions) (copies : Names) (root : String) (order : List String) : Prop where
  scan : Scan (targetsOf l o copies root) [root] [] order
  unique : order.Nodup
  exact : ∀ n, n ∈ order ↔ Needed l o copies root n

theorem gathered (ran : l.gather o copies reads root = .ok out) :
    ∃ order, Closure l o copies root order ∧ (∀ n, n ∈ out.members ↔ Needed l o copies root n) ∧
      FromRows reads.bodies (order.map (l.part o copies root)) out.value := by
  obtain ⟨order,walk,table,value⟩ := foldFromRoots_order ran
  change reachableFromRoots [root] (targetsOf l o copies root) = .ok order at walk
  obtain ⟨unique,paths,_⟩ := reachableFromRoots_exact walk
  have exact_ := fun n => (paths n).trans needed_iff
  refine ⟨order,⟨reachableFromRoots_scan walk,unique,exact_⟩,fun n => ?_,?_⟩
  · rw [Std.HashSet.mem_iff_contains,table,List.contains_iff_mem,exact_]
  · rw [value]
    exact collected _ _

end ViveProofs.Packages.Contents
