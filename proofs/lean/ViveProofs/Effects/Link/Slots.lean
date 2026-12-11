-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Keys
import ViveProofs.Effects.Link.Order

/-! The sequence of names entering elaboration is a subsequence of
    the linker's keys. Resolving forwards can replace bodies but
    retains every declaration name and its position. -/
namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Vive.Core.Result (bind_ok)

def linkedNames (xs : Units) := xs.toList.flatMap fun x => labels x.2.declarations

theorem same_decl (ok : DistinctNames (linkedNames units)) (u_ : u ∈ units) (d_ : d ∈ u.2.declarations)
    (v_ : v ∈ units) (e_ : e ∈ v.2.declarations) (eq : d.name.text = e.name.text) : d = e := by
  let declarations := units.toList.flatMap (fun u => u.2.declarations.toList)
  have keys : (declarations.map (·.name.text)).Nodup := by
    simpa [declarations,List.map_flatMap,linkedNames,labels] using ok.unique
  exact unique_key _ _ keys (List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr u_,Array.mem_toList.mpr d_⟩)
    (List.mem_flatMap.mpr ⟨_,Array.mem_toList.mpr v_,Array.mem_toList.mpr e_⟩) eq

private theorem renamed {g : ModuleGraph} (mem : u ∈ g.modules) (run : Symbols.rename g u d = .ok out) :
    out.name.text = resolvedName g u d := by
  unfold Symbols.rename at run
  unfold resolvedName
  dsimp only at *
  split at run
  · rename_i qualified
    rw [if_pos qualified]
    unfold declaration at run
    dsimp only at run
    rw [Symbols.owner mem] at run
    repeat' first
      | (cases Except.ok.inj run; rfl)
      | obtain ⟨_,_,run⟩ := bind_ok run
      | split at run
  · rename_i direct
    rw [if_neg direct]
    cases Except.ok.inj run
    rfl

private theorem project {f : α → γ} {g : β → γ} (h : ViveProofs.Surface.Rewrite.Paired r xs ys)
    (step : ∀ x ∈ xs, ∀ y, r x y → g y = f x) : ys.toList.map g = xs.toList.map f := by
  rw [←Array.toList_map,←Array.toList_map]
  congr 1
  apply Array.ext (by simpa using h.1.symm)
  intro i a b
  simp only [Array.getElem_map]
  exact step _ (Array.getElem_mem _) _ (h.2 i _ _)

theorem Collect.names (ok : Collect g pre) : linkedNames pre.linked.units = keys g := by
  apply congrArg List.flatten
  refine project ok.ordered ?_
  intro u hit _ pair
  exact project pair.declarations (fun _ _ _ run => renamed hit run)

private theorem replaced (d : Decl) : (Resolve.replace root mod fw d).name = d.name := same_name ..

private theorem forwarded : linkedNames (materialize root fw out).units = linkedNames out.units := by
  unfold linkedNames materialize
  dsimp only
  rw [Array.toList_map,List.flatMap_map]
  simp [labels,List.map_map,Function.comp_def,replaced]

theorem linked_keys (run : linkGraph g host = .ok out) : linkedNames out.units = keys g := by
  cases eq : (Names.collect g).qualifiedTypes with
  | false =>
    obtain ⟨_,ok,rfl⟩ := unqualified run eq
    exact Collect.names ok
  | true =>
    obtain ⟨_,_,ok,_,rfl⟩ := Forward.member run eq
    exact forwarded.trans (Collect.names ok)

open Elaboration (Work workList)

def workNames (ws : Array Work) := ws.toList.map (·.decl.name.text)

private theorem one_filter (u : String × ParsedModule) (xs : List Decl) (start : Array Work) :
    (workNames (xs.foldl (Work.collect u) start)).Sublist (workNames start ++ xs.map (·.name.text)) := by
  induction xs generalizing start with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons,List.map_cons]
    refine (ih _).trans ?_
    unfold Work.collect
    split <;> try split
    all_goals simp [workNames]

theorem work_names (sources : Units) : (workNames (workList sources)).Sublist (linkedNames sources) := by
  unfold workList linkedNames
  rw [←Array.foldl_toList]
  generalize sources.toList = us
  suffices ∀ start : Array Work, (workNames (us.foldl (fun rows src => src.2.declarations.foldl (Work.collect src) rows) start)).Sublist
      (workNames start ++ us.flatMap (fun p => labels p.2.declarations)) from this #[]
  intro start
  induction us generalizing start with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons,List.flatMap_cons,←List.append_assoc,←Array.foldl_toList]
    exact (ih _).trans ((one_filter u _ _).append_right _)

theorem DistinctNames.sublist (h : DistinctNames xs) (sub : ys.Sublist xs) : DistinctNames ys :=
  ⟨fun n mem => h.plain n (sub.subset mem),List.Pairwise.sublist sub h.unique⟩

theorem linked_distinct (ids : Identifiers g) (run : linkGraph g host = .ok out) :
    DistinctNames (workNames (workList out.units)) :=
  ((linked_keys run).symm ▸ ids.keys).sublist (work_names out.units)

end ViveProofs.Effects.Link
