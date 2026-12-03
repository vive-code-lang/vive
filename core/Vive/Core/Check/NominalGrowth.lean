-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import Vive.Core.Typing.Growth
import Vive.Core.TypeGrowth.Sources
import Vive.ControlFlow.Levels.Complete

/-! The complete field dependency order supplies a strict level for
    every nominal reference. Recursive layouts use the parameter
    graph, requiring a strict increase only under a constructor. -/
namespace Vive.Core.Check

namespace NominalGrowth

open TypeGrowth (Edge Vertex)
open Typing.Nominals (parts terms mem_terms Ranked Origin origin_iff)

private def ownName : Ty → List String
  | .named n _ => [n]
  | _ => []

private theorem names (t : Ty) : recordDeps t = ownName t ++ (parts t).flatMap recordDeps := by
  cases t <;> simp [recordDeps,ownName,parts]

theorem named (m : .named n ts ∈ terms t) : n ∈ recordDeps t := by
  rw [names]
  rcases mem_terms.mp m with rfl | ⟨c,h,hit⟩
  · exact List.mem_append_left _ List.mem_cons_self
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,named hit⟩)
termination_by sizeOf t
decreasing_by exact Typing.Nominals.smaller h

private def ownVar (outer : Bool) : Ty → List (String × Bool)
  | .var n => [(n,outer)]
  | _ => []

private theorem occurs (t : Ty) (outer) :
    TypeGrowth.variables t outer = ownVar outer t ++ (parts t).flatMap (fun s => TypeGrowth.variables s true) := by
  cases t <;> simp [TypeGrowth.variables,ownVar,parts]

private theorem used (m : .var x ∈ terms t) (outer) : ∃ b, (x,b) ∈ TypeGrowth.variables t outer := by
  rw [occurs]
  rcases mem_terms.mp m with rfl | ⟨c,h,hit⟩
  · exact ⟨_,List.mem_append_left _ List.mem_cons_self⟩
  obtain ⟨b,hb⟩ := used hit true
  exact ⟨b,List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,h,hb⟩)⟩
termination_by sizeOf t
decreasing_by exact Typing.Nominals.smaller h

theorem marked (m : .var x ∈ terms t) : (x,t != .var x) ∈ TypeGrowth.variables t := by
  obtain ⟨b,hit⟩ := used m false
  by_cases v : ∃ n, t = Ty.var n
  · obtain ⟨n,rfl⟩ := v
    simp_all [TypeGrowth.variables]
  have other : t ≠ .var x := fun bad => v ⟨_,bad⟩
  rw [bne_iff_ne.mpr other]; simpa [TypeGrowth.under v hit] using hit

abbrev Records := Std.HashMap String Record

private def own (ns : Records) (caller : String) (es : List Edge) : Ty → List Edge
  | .named n args => TypeGrowth.add es caller n ((ns[n]?.map Record.params).getD []) args
  | _ => es

private theorem parts_eq (ns caller es t) :
    fieldInstances ns caller es t = (parts t).foldl (fieldInstances ns caller) (own ns caller es t) := by
  cases t <;> simp [fieldInstances,parts,own]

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
  rw [parts_eq]
  have step (c) (h : c ∈ parts t) := keeps ns caller c
  have more := accumulate step (own ns caller es t)
  intro e mem
  apply more
  unfold own
  split
  · exact TypeGrowth.retains _ _ _ _ _ mem
  · exact mem
termination_by sizeOf t
decreasing_by exact Typing.Nominals.smaller h

theorem supplies (ns caller) (site : .named n args ∈ terms t) (es) :
    TypeGrowth.Supplies (fieldInstances ns caller es t) caller n ((ns[n]?.map Record.params).getD []) args := by
  intro e h
  rw [parts_eq]
  rcases mem_terms.mp site with rfl | ⟨c,hc,inside⟩
  · exact accumulate (fun x _ => keeps ns caller x) _ (TypeGrowth.supplies _ _ _ _ _ h)
  exact cover (fun x _ => keeps ns caller x) hc (fun prev => supplies ns caller inside prev h) _
termination_by sizeOf t
decreasing_by exact Typing.Nominals.smaller hc

def edges (rs : List Record) (ns : Records) := rs.foldl (fun acc r =>
  r.fields.foldl (fun acc f => fieldInstances ns r.name acc f.ty) acc) []

private theorem swap {xs : List α} {ys : List β} (mem : (x,y) ∈ xs.zip ys) : (y,x) ∈ ys.zip xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all
  rcases mem with ⟨rfl,rfl⟩ | later <;> simp_all

def Named (rs : List Record) (ns : Records) := ∀ n, ns[n]? = findDecl? rs Record.name n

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
    exact TypeGrowth.emits (swap slot) (marked used)

theorem recursive (names : Named rs ns) (ok : TypeGrowth.check (edges rs ns) = .ok ()) :
    Ranked rs (TypeGrowth.rank (edges rs ns)) :=
  fun _ m => TypeGrowth.supports ok (covered names m)

def ids (rs : List Record) := Std.HashMap.ofList ((rs.map Record.name).zipIdx)

private theorem position {rs : List Record} {r : Record} {i : Nat} (unique : (rs.map Record.name).Nodup) (hit : rs[i]? = some r) :
    (ids rs)[r.name]? = some i := by
  apply Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _)
  · have h : (((rs.map Record.name).zipIdx).map Prod.fst).Nodup := by simpa using unique
    simpa only [List.Nodup,List.pairwise_map,beq_eq_false_iff_ne] using h
  · apply List.mem_zipIdx_iff_getElem?.mpr
    simp [hit]

private theorem highest {xs : List Nat} (mem : h ∈ xs) : h ≤ xs.foldr max 0 := by
  induction mem with
  | head => exact Nat.le_max_left ..
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)

def recordRank (rs : List Record) (levels : Array Nat) (v : Vertex) :=
  levels.toList.foldr max 0 - ControlFlow.Levels.height levels ((ids rs)[v.1]?.getD 0)

theorem acyclic (unique : (rs.map Record.name).Nodup) (ok : dependencyLevels rs = some levels) :
    Ranked rs (recordRank rs levels) := by
  have deps := ControlFlow.Levels.ranks ok
  have size := (ControlFlow.Levels.solved ok).1
  intro e m
  cases origin_iff.mp m with
  | @field n args key t x r f mem visible site slot used =>
    obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨hi,get⟩ := List.getElem?_eq_some_iff.mp hit
    have bounds : i < rs.toArray.size := by simpa
    have row : rs.toArray[i]! = r := by rw [getElem!_pos rs.toArray i bounds,List.getElem_toArray,get]
    obtain ⟨j,_,child,decrease⟩ := deps i bounds n (by dsimp only; rw [row]; exact List.mem_flatMap.mpr ⟨f,visible,named site⟩)
    have parent := position unique hit
    change (ids rs)[n]? = some j at child
    have count : i < levels.size := size.symm ▸ bounds
    have max_ : ControlFlow.Levels.height levels i ≤ levels.toList.foldr max 0 := by
      simp only [ControlFlow.Levels.height,Array.getElem?_eq_getElem count,Option.getD_some]
      exact highest (Array.mem_toList.mpr (Array.getElem_mem count))
    simp only [recordRank,parent,child,Option.getD_some]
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
    exact ⟨_,recursive names accept⟩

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

theorem records_ranked (ok : checkRecords p = .ok sorted) :
    ∃ r, Typing.Nominals.Ranked p.records r ∧ Typing.Nominals.Ranked sorted r := by
  have unique := records_distinct ok
  obtain ⟨_,_,rest⟩ := Result.bind_ok ok
  obtain ⟨_,_,order_⟩ := Result.bind_ok rest
  obtain ⟨r,ranked⟩ := NominalGrowth.ordered unique (indexed_findDecl? unique) order_
  exact ⟨r,ranked,NominalGrowth.perm ranked unique (orderRecords_perm order_).symm⟩

theorem records_admitted (ok : checkDeclarations p locals recheck = .ok rs) : Typing.Nominals.Admitted rs := by
  obtain ⟨_,checked⟩ := records_checked ok
  obtain ⟨r,ranked,_⟩ := records_ranked checked
  exact (NominalGrowth.perm ranked (records_distinct checked) (declaration_records ok).symm).admitted

end Vive.Core.Check
