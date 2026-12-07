-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Contents

/-! VC-017. Inventory of one non-host object in the link plan. The
    certificate records every body, boundary, import and price read. -/
namespace ViveProofs.Packages.WorkerRecipe
open Vive.Core Vive.Compiler.Package

def copies (l : Placement) (o : RecipeOptions) (member : String) := (l.copies o.optimize member).1
def examined (l : Placement) (o : RecipeOptions) (member : String) := (l.copies o.optimize member).2
def part (l : Placement) (o : RecipeOptions) (member : String) := l.part o (copies l o member) member

abbrev Cut (l : Placement) (o : RecipeOptions) (member n : String) := Contents.Cut l o (copies l o member) member n
abbrev Needed (l : Placement) (o : RecipeOptions) (member n : String) := Contents.Needed l o (copies l o member) member n

def types (bodies : List Body) := bodies.flatMap fun b => b.decl.slots.map (·.ty)
def handles (records : List Record) (bodies : List Body) :=
  (bodies.flatMap fun q => Foreign.hostOwners records q.decl).eraseDups

open Vive.Analysis.Reachable

def tableRoots (l : Placement) (o : RecipeOptions) (member : String) (order : List String) :=
  (order.map (part l o member)).reverse.filterMap Part.initializer?

def tableCalls (l : Placement) (n : String) : Result (List String) :=
  .ok (l.dependencies l.workers.byName[n]!)

theorem tableNames : l.initializerNames roots = reachableFromRoots roots (tableCalls l) := by
  cases roots with
  | nil => exact (result_of_scan (.finish)).symm
  | cons _ _ => rfl

theorem tableRoot (hit : n ∈ tableRoots l o member order) : n ∈ order := by
  obtain ⟨entry,at_,selected⟩ := List.mem_filterMap.mp hit
  obtain ⟨key,seen,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp at_)
  unfold Part.initializer? at selected
  split at selected
  · rw [←Option.some.inj selected,part,Contents.name]
    exact seen
  · contradiction

structure Certificate (l : Placement) (o : RecipeOptions) (member : String) (r : Recipe) (uses : UnitReads)
    (order : List String) : Prop where
  closure : Contents.Closure l o (copies l o member) member order
  symbol : r.symbol = member
  entry : r.root = member
  internal : r.host = false
  fresh : r.freshBanks = l.convention.fresh member
  flags : r.flags = l.convention.flags.getD member 0
  runtime : r.runtime = l.convention.runtime member
  optimize : r.optimize = o.optimize
  debug : r.debugDirs? = o.debugDirs?
  ranges : r.entryRanges = []
  header : r.inlineBodies = []
  state : r.stateTypes = handles r.records r.bodies
  bodies : r.bodies = (order.map (part l o member)).map Part.body
  records : recordsFor l.workers.graph (types r.bodies) = .ok r.records
  residents : ∀ row, row ∈ r.residents ↔ row ∈ l.workers.graph.residentEdits ∧ Needed l o member row.1
  imports : r.imports = ((order.map (part l o member)).reverse.flatMap Contents.imports).eraseDups
  effects : r.effects = (order.map (part l o member)).reverse.filterMap Contents.effect
  ownsEntry : uses.ownsEntry = (!l.boundaries.contains member && l.convention.fresh member &&
    (hostStateTypes l.workers.graph.records l.workers.byName[member]!.decl).isEmpty)
  tables : ∃ names, l.initializerNames (tableRoots l o member order) = .ok names ∧
    r.initializers? = l.initializers? names
  reads : ∀ n, n ∈ uses.bodies ↔
    (n ∈ (examined l o member).bodies ∨ Reach (tableRoots l o member order) (tableCalls l) n) ∨
    ∃ k, Needed l o member k ∧ Contents.Read (part l o member k) n
  boundaries : ∀ n, n ∈ uses.boundaries ↔ Needed l o member n ∧ Cut l o member n
  prices : ∀ n, n ∈ uses.prices ↔ n ∈ (examined l o member).prices ∧ n ∉ uses.bodies

variable {l : Placement} {o : RecipeOptions} {m n : String} {r : Recipe} {uses : UnitReads} {order : List String}

theorem built (ran : buildWorker l o m = .ok (r,uses)) : ∃ order, Certificate l o m r uses order := by
  obtain ⟨collected,run,more⟩ := Result.bind_ok ran
  obtain ⟨records,have_,more⟩ := Result.bind_ok more
  obtain ⟨names,tables,done⟩ := Result.bind_ok more
  change l.gather o (copies l o m) (examined l o m) m = .ok collected at run
  obtain ⟨order,paths,needed,rows⟩ := Contents.gathered run
  rw [rows.tables] at tables
  change l.initializerNames (tableRoots l o m order) = .ok names at tables
  have reached := (reachableFromRoots_exact (tableNames ▸ tables)).2.1
  cases done
  refine ⟨order,paths,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rows.bodies,have_,?_,?_,rows.effects,rfl,⟨names,tables,rfl⟩,?_,?_,?_⟩
  · intro row
    simp only [List.mem_filter,←Std.HashSet.mem_iff_contains,needed]
  · exact congrArg List.eraseDups rows.included
  · intro n
    change n ∈ (collected.value.reads.insertMany names).toList ↔ _
    simp [Std.HashSet.mem_insertMany_list,rows.reads,paths.exact,reached,part,exists_image,or_left_comm,or_assoc,or_comm]
  · intro n
    simp [rows.contacts,paths.exact,exists_image,Contents.contact,←and_assoc]
  · intro n
    change n ∈ (examined l o m).prices.toList.filter (!(collected.value.reads.insertMany names).contains ·) ↔ _
    simp [Std.HashSet.mem_iff_contains]

namespace Certificate
variable (h : Certificate l o m r uses order)
include h

/-- Every body and linked signature in this translation unit has a
    path from its sole root. Conversely every required symbol has a body. -/
theorem body {b : Body} : b ∈ r.bodies ↔ ∃ n, Needed l o m n ∧
    ((Cut l o m n ∧ (l.facts.read n).body = b) ∨
      (¬Cut l o m n ∧ Body.pack (Contents.localBody l o m n) = b)) := by
  have choice (n) : (part l o m n).body = b ↔
      ((Cut l o m n ∧ (l.facts.read n).body = b) ∨
        (¬Cut l o m n ∧ Body.pack (Contents.localBody l o m n) = b)) := by
    by_cases cut : Cut l o m n
    · simp [cut,part,Contents.signature cut]
    · simp [cut,part,Contents.opened cut]
  simp [h.bodies,h.closure.exact,choice]

/-- Evaluation reads the original checked instructions at every reachable
    procedure, including helpers separated from their native caller. -/
theorem initializerBody {b : Body} :
    b ∈ r.initializers?.toList.flatMap Initializers.bodies ↔
      ∃ n, Reach (tableRoots l o m order) (tableCalls l) n ∧ Body.pack l.workers.byName[n]! = b := by
  obtain ⟨names,walk,image⟩ := h.tables
  have reached := (reachableFromRoots_exact (tableNames ▸ walk)).2.1
  simp only [← reached]
  rw [image,Placement.initializers?]
  cases names <;> simp [List.mem_map, eq_comm (a:=b)]

/-- Every disposer needed by a supplied method travels with the worker
    that emits it, even when the worker only calls that method. -/
theorem handle {t : Ty} : t ∈ r.stateTypes ↔
    ∃ b ∈ r.bodies, t ∈ Foreign.hostOwners r.records b.decl := by
  simp only [h.state, handles, mem_eraseDups, List.mem_flatMap]

theorem count : r.bodies.length = order.length := by simp [h.bodies]

theorem own : Body.pack (Contents.localBody l o m m) ∈ r.bodies := by
  apply h.body.mpr
  exact ⟨m,.root,.inr ⟨fun c => c.1 rfl,rfl⟩⟩

theorem boundary (read : n ∈ uses.boundaries) :
    (l.facts.read n).body ∈ r.bodies ∧ Cut l o m n := by
  obtain ⟨path,cut⟩ := (h.boundaries _).mp read
  exact ⟨h.body.mpr ⟨n,path,.inl ⟨cut,rfl⟩⟩,cut⟩

theorem included : n ∈ r.imports ↔ ∃ k, Needed l o m k ∧ n ∈ Contents.imports (part l o m k) := by
  simp [h.imports,mem_eraseDups,h.closure.exact,exists_image]

theorem prices_disjoint (price : n ∈ uses.prices) : n ∉ uses.bodies := ((h.prices _).mp price).2

end Certificate

end ViveProofs.Packages.WorkerRecipe
