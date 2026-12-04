-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Instantiation

/-! The fast declaration-order pass ranks every syntactic nominal dependency. Induction over the reported levels justifies layout after substitution, including nested arguments. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Check.NominalGrowth

private def height (rs : List Record) (rank : Array Nat) (n : String) :=
  Vive.ControlFlow.Levels.height rank ((ids rs)[n]?.getD 0)

private theorem earlier (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank)
    (m : r ∈ rs) (f : a ∈ r.fields) (n : k ∈ Check.recordDeps a.ty) :
    k ∈ rs.map Record.name ∧ height rs rank k < height rs rank r.name := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem m
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hit
  have valid : i < rs.toArray.size := by simpa
  have row : rs.toArray[i]! = r := by rw [getElem!_pos rs.toArray i valid,List.getElem_toArray,e]
  obtain ⟨j,_,child,before⟩ := Vive.ControlFlow.Levels.ranks h i valid k
    (by change k ∈ rs.toArray[i]!.fields.flatMap (fun f=>Check.recordDeps f.ty); rw [row]; exact List.mem_flatMap.mpr ⟨a,f,n⟩)
  change (ids rs)[k]? = some j at child
  constructor
  · have present : k ∈ ids rs := by
      apply Classical.byContradiction
      intro no
      rw [getElem?_neg _ _ no] at child
      contradiction
    simpa [ids,Std.HashMap.mem_ofList] using present
  simp only [height,position unique hit,child,Option.getD_some]
  exact before

private theorem header (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank)
    (embed : Embeds rs target) (n : String) (has : n ∈ rs.map Record.name) : Parametric target n := by
  obtain ⟨r,m,same⟩ := List.mem_map.mp has
  intro ts args
  rw [←same]
  apply (embed _ m).nominal
  intro slot known_
  apply instantiate (assigned r.params args)
  intro k dep
  exact header unique h embed k (earlier unique h m known_ dep).1
termination_by height rs rank n
decreasing_by rw [←same];exact (earlier unique h m known_ dep).2

theorem dependency_in (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank)
    (embed : Embeds rs target) : Supplies rs target :=
  fun _ m => header unique h embed _ (List.mem_map_of_mem m)

theorem dependency (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank) : Layouts rs :=
  (dependency_in unique h (.self unique)).layouts

end ViveProofs.Cost.Inline
