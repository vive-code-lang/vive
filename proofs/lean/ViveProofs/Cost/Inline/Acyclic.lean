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
    height rs rank k < height rs rank r.name := by
  obtain ⟨i,hit⟩ := List.getElem?_of_mem m
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp hit
  have valid : i < rs.toArray.size := by simpa
  have row : rs.toArray[i]! = r := by rw [getElem!_pos rs.toArray i valid,List.getElem_toArray,e]
  obtain ⟨j,_,child,before⟩ := Vive.ControlFlow.Levels.ranks h i valid k
    (by change k ∈ rs.toArray[i]!.fields.flatMap (fun f=>Check.recordDeps f.ty); rw [row]; exact List.mem_flatMap.mpr ⟨a,f,n⟩)
  change (ids rs)[k]? = some j at child
  simp only [height,position unique hit,child,Option.getD_some]
  exact before

private theorem header (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank) (n : String) :
    Parametric rs n := by
  cases lookup_ : findDecl? rs Record.name n
  · exact missing lookup_
  rename_i r
  obtain ⟨m,same⟩ := findDecl?_member lookup_
  intro ts args
  apply nominal lookup_
  intro slot known_
  apply instantiate (assigned r.params args)
  intro k dep
  exact header unique h k
termination_by height rs rank n
decreasing_by rw [←same];exact earlier unique h m known_ dep

theorem dependency (unique : (rs.map Record.name).Nodup) (h : Check.dependencyLevels rs = some rank) : Layouts rs :=
  layouts (header unique h)

end ViveProofs.Cost.Inline
