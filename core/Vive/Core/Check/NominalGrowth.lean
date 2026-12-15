-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import Vive.Core.Typing.Growth
import Vive.Core.TypeGrowth.Terms
import Vive.ControlFlow.Levels.Complete

/-! The complete field dependency order supplies a strict level for
    every nominal reference. Recursive layouts use the parameter
    graph, requiring a strict increase only under a constructor. -/
namespace Vive.Core.Check

namespace NominalGrowth

open TypeGrowth (Edge Vertex)
open Typing.Nominals (parts terms mem_terms Ranked Origin origin_iff)

private def ownName : Ty → Option String
  | .named n _ => some n
  | _ => none

private theorem collect (ns : List String) (t : Ty) :
    collectDeps ns t = ((terms t).filterMap ownName).foldl (fun xs n => id n :: xs) ns := by
  rw [collectDeps,Typing.Nominals.foldNamed_eq,List.foldl_filterMap]
  congr 1
  funext xs u
  cases u <;> rfl

private theorem names (t : Ty) : recordDeps t = (terms t).filterMap ownName := by
  rw [recordDeps,collect,List.foldl_flip_cons_eq_append]
  simp

theorem prerequisites_eq (r : Record) :
    prerequisites r = r.fields.flatMap (fun f => recordDeps f.ty) := by
  rw [prerequisites,List.reverse_eq_iff]
  calc
    _ = (r.fields.flatMap (fun f => recordDeps f.ty)).foldl (fun xs n => id n :: xs) [] := by
      simp only [List.flatMap_def,List.foldl_flatten,List.foldl_map,collect,names]
    _ = _ := by rw [List.foldl_flip_cons_eq_append]; simp

theorem named (m : .named n ts ∈ terms t) : n ∈ recordDeps t := by
  rw [names]
  exact List.mem_filterMap.mpr ⟨_,m,rfl⟩

theorem appliedDeps (n : String) (ts : List Ty) : recordDeps (.named n ts) = n :: ts.flatMap recordDeps := by
  rw [names,terms]
  simp [parts,ownName,List.filterMap_flatMap,← names]

abbrev Records := String → Option Record

private def own (ns : Records) (caller : String) :=
  Typing.Nominals.onNamed fun es n args => TypeGrowth.add es caller n (((ns n).map Record.params).getD []) args

private theorem instances (ns caller es t) :
    fieldInstances ns caller es t = (terms t).foldl (own ns caller) es :=
  Typing.Nominals.foldNamed_eq _ _ _

private theorem retained (ns caller) (t : Ty) (es) : es ⊆ own ns caller es t := by
  unfold own Typing.Nominals.onNamed
  split
  · exact TypeGrowth.retains _ _ _ _ _
  · exact fun _ h => h

private theorem accumulate {f : List Edge → α → List Edge} {xs : List α}
    (step : ∀ x ∈ xs, ∀ es, es ⊆ f es x) (seed) : seed ⊆ xs.foldl f seed := by
  induction xs generalizing seed with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp step
    exact fun _ h => ih more _ (first _ h)

private theorem cover {f : List Edge → α → List Edge} {xs : List α}
    (step : ∀ x ∈ xs, ∀ es, es ⊆ f es x) (member : y ∈ xs) (emits : ∀ es, e ∈ f es y) (seed) :
    e ∈ xs.foldl f seed := by
  induction member generalizing seed with
  | head => exact accumulate (List.forall_mem_cons.mp step).2 _ (emits _)
  | tail _ _ ih => exact ih (List.forall_mem_cons.mp step).2 _

private theorem keeps (ns caller) (t : Ty) (es) : es ⊆ fieldInstances ns caller es t := by
  rw [instances]
  exact accumulate (fun u _ => retained ns caller u) es

theorem supplies (ns caller) (site : .named n args ∈ terms t) (es) :
    TypeGrowth.Supplies (fieldInstances ns caller es t) caller n (((ns n).map Record.params).getD []) args := by
  intro e h
  rw [instances]
  exact cover (fun u _ => retained ns caller u) site (fun _ => TypeGrowth.supplies _ _ _ _ _ h) es

def edges (rs : List Record) (ns : Records) := rs.foldl (fun acc r =>
  r.fields.foldl (fun acc f => fieldInstances ns r.name acc f.ty) acc) []

private theorem swap {xs : List α} {ys : List β} (mem : (x,y) ∈ xs.zip ys) : (y,x) ∈ ys.zip xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all
  rcases mem with ⟨rfl,rfl⟩ | later <;> simp_all

def Named (rs : List Record) (ns : Records) := ∀ n, ns n = findDecl? rs Record.name n

theorem covered (names : Named rs ns) : Typing.Nominals.dependencies rs ⊆ edges rs ns := by
  intro e m
  cases origin_iff.mp m with
  | @field n args key t x r f mem visible site slot used =>
    apply cover (fun q _ => accumulate (fun field _ => keeps ns q.name field.ty)) mem
    intro prior
    apply cover (fun field _ => keeps ns r.name field.ty) visible
    intro prev
    apply supplies ns r.name site prev
    rw [names]
    exact TypeGrowth.emits (swap slot) (TypeGrowth.term_marked used)

theorem recursive (names : Named rs ns) (ok : TypeGrowth.check (edges rs ns) = .ok ()) :
    Ranked rs (TypeGrowth.rank (edges rs ns)) :=
  fun _ m => TypeGrowth.supports ok (covered names m)

def ids (rs : List Record) := Std.HashMap.ofList ((rs.map Record.name).zipIdx)

theorem position {rs : List Record} {r : Record} {i : Nat} (unique : (rs.map Record.name).Nodup) (hit : rs[i]? = some r) :
    (ids rs)[r.name]? = some i := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _)
  · have h : (((rs.map Record.name).zipIdx).map Prod.fst).Nodup := by simpa using unique
    simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using h
  · apply List.mem_zipIdx_iff_getElem?.mpr
    simp [hit]

def height (rs : List Record) (levels : Array Nat) (n : String) :=
  ControlFlow.Levels.height levels ((ids rs)[n]?.getD 0)

/-- Every named dependency occupies a strictly lower level than its record. -/
theorem prerequisite (unique : (rs.map Record.name).Nodup) (ok : dependencyLevels rs = some levels)
    (mem : r ∈ rs) (field : f ∈ r.fields) (dep : n ∈ recordDeps f.ty) :
    n ∈ rs.map Record.name ∧ height rs levels n < height rs levels r.name := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  obtain ⟨hi,get⟩ := List.getElem?_eq_some_iff.mp hit
  have bounds : i < rs.toArray.size := by simpa
  have row : rs.toArray[i]! = r := by rw [getElem!_pos rs.toArray i bounds,List.getElem_toArray,get]
  obtain ⟨j,_,child,lt⟩ := ControlFlow.Levels.ranks ok i bounds n (by
    change n ∈ prerequisites rs.toArray[i]!
    rw [row,prerequisites_eq]
    exact List.mem_flatMap.mpr ⟨f,field,dep⟩)
  change (ids rs)[n]? = some j at child
  simp only [height,position unique hit,child,Option.getD_some]
  have present : n ∈ ids rs := by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,child]
  exact ⟨by simpa [ids,Std.HashMap.mem_ofList] using present,lt⟩

def recordRank (rs : List Record) (levels : Array Nat) (v : Vertex) :=
  levels.foldl max 0 - height rs levels v.1

theorem acyclic (unique : (rs.map Record.name).Nodup) (ok : dependencyLevels rs = some levels) :
    Ranked rs (recordRank rs levels) := by
  intro e m
  cases origin_iff.mp m with
  | @field n args key t x r f mem visible site slot used =>
    have decrease := (prerequisite unique ok mem visible (named site)).2
    have bound : height rs levels r.name ≤ levels.foldl max 0 := by
      simpa only [height,ControlFlow.Levels.height,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] using
        levelBound levels ((ids rs)[r.name]?.getD 0)
    simp only [recordRank]
    split <;> omega

theorem ordered (unique : (rs.map Record.name).Nodup) (names : Named rs ns)
    (ok : orderRecords rs ns = .ok sorted) : ∃ r, Ranked rs r := by
  unfold orderRecords at ok
  cases h : dependencyLevels rs with
  | some levels => exact ⟨_,acyclic unique h⟩
  | none =>
    rw [h] at ok
    obtain ⟨_,_,hit⟩ := Result.bind_ok ok
    obtain ⟨_,accept,_⟩ := Result.bind_ok hit
    exact ⟨_,recursive names (TypeGrowth.checked accept)⟩

theorem perm (ok : Ranked xs r) (unique : (xs.map Record.name).Nodup) (same : xs.Perm ys) : Ranked ys r := by
  intro e h
  apply ok
  rw [origin_iff]
  have names := findDecl?_perm same unique
  cases origin_iff.mp h with
  | field row f term arg used =>
    rw [←names] at arg
    exact .field (same.mem_iff.mpr row) f term arg used

end NominalGrowth

theorem CheckedRecords.ranked (scope : CheckedRecords source sorted) :
    ∃ r, Typing.Nominals.Ranked source r ∧ Typing.Nominals.Ranked sorted r := by
  obtain ⟨r,ranked⟩ := NominalGrowth.ordered scope.distinct (fun _ => rfl) scope.order
  exact ⟨r,ranked,NominalGrowth.perm ranked scope.distinct scope.perm.symm⟩

theorem CheckedRecords.admitted (scope : CheckedRecords source rs) : Typing.Nominals.Admitted rs := by
  obtain ⟨_,_,ranked⟩ := scope.ranked
  exact ranked.admitted

end Vive.Core.Check
