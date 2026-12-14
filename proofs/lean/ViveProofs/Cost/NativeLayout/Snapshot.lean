-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Postorder.Closure
import Vive.Core.Native.HostABI.Snapshot
import Vive.Core.Result.Lists
import Vive.Core.Requirements.StructuralProof

/-! The host checks a snapshot in one walk. Each accepted node must admit
    its inline layout and both permissions over the same ordered fields. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Foreign Vive.Analysis.Reachable

private abbrev snapshot (rs : List Record) := headerStep rs false (snapshot := true)
private abbrev copy (rs : List Record) := ValueUse.duplicate.step (findDecl? rs Record.name)
private abbrev forget (rs : List Record) := ValueUse.forget.step (findDecl? rs Record.name)
private abbrev header (rs : List Record) := headerStep rs true

private theorem readStep (rs : List Record) (t : Ty) (xs ys zs : List Ty) :
    (ParamStep.children (snapshot rs) t = .ok xs ∧ ys = xs ∧ zs = xs) ↔
    ParamStep.children (header rs) t = .ok xs ∧ ParamStep.children (copy rs) t = .ok ys ∧
      ParamStep.children (forget rs) t = .ok zs := by
  have d : (ValueUse.duplicate == ValueUse.share) = false := rfl
  have f : (ValueUse.forget == ValueUse.share) = false := rfl
  cases t
  case named n args =>
    cases row : findDecl? rs Record.name n with
    | none => simp [ParamStep.children,ParamStep.expand,snapshot,header,copy,forget,headerStep,d,f,
        ValueUse.step,ParamStep.value,row]
    | some r =>
      have test (b : Prop) [Decidable b] (fs : List Field) (ts : List Ty) :
          ParamStep.expand ((guard b : Option Unit).bind fun _ => some (.fields fs)) = .ok ts ↔
            b ∧ fs.map Field.ty = ts := by by_cases h : b <;> simp [h,guard,failure,ParamStep.expand]
      simp [ParamStep.children,snapshot,header,copy,forget,headerStep,d,f,ValueUse.step,ParamStep.value,
            row,Record.isScoped,Function.comp_def,test]
      constructor <;> intro h <;> simp_all
      exact ⟨h.2.1.2.symm.trans h.1.2,h.2.2.2.symm.trans h.1.2⟩
  all_goals simp [ParamStep.children,ParamStep.expand,snapshot,header,copy,forget,headerStep,Ty.isScalar,
    d,f,ValueUse.step,ParamStep.value] <;> intro h <;> subst xs <;> simp [eq_comm]

/-- The structural walk is exact, including specializations and recursive layouts. -/
theorem snapshot_iff (rs : List Record) (t : Ty) :
    admitsSnapshot rs t ↔
      (t.useParams rs .duplicate).isSome ∧ (t.useParams rs .forget).isSome ∧ headerValue rs t true := by
  constructor
  · intro ok
    obtain ⟨ts,seed,closed⟩ := admits_iff_finite_solution.mp (Ty.collectParams_iff.mp ok)
    have support (s : Ty → Option ParamStep)
        (lift : ∀ u xs, ParamStep.children (snapshot rs) u = .ok xs → ParamStep.children s u = .ok xs) :
        (t.collectParams s).isSome := by
      refine Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨ts,seed,?_⟩)
      intro u m
      obtain ⟨xs,h,k⟩ := closed u m
      exact ⟨xs,lift _ _ h,k⟩
    exact ⟨support _ fun u xs h => ((readStep rs u xs xs xs).mp ⟨h,rfl,rfl⟩).2.1,
      support _ fun u xs h => ((readStep rs u xs xs xs).mp ⟨h,rfl,rfl⟩).2.2,
      support _ fun u xs h => ((readStep rs u xs xs xs).mp ⟨h,rfl,rfl⟩).1⟩
  · rintro ⟨d,f,h⟩
    obtain ⟨ts,seed,closed⟩ := admits_iff_finite_solution.mp (Ty.collectParams_iff.mp h)
    let kept := ts.filter fun u => (u.collectParams (copy rs)).isSome && (u.collectParams (forget rs)).isSome
    refine Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨kept,?_,?_⟩)
    · intro u m
      cases List.mem_singleton.mp m
      simp only [kept,List.mem_filter,Bool.and_eq_true]
      exact ⟨seed _ m,d,f⟩
    intro u m
    simp only [kept,List.mem_filter,Bool.and_eq_true] at m
    obtain ⟨xs,ah,hall⟩ := closed u m.1
    obtain ⟨ys,ad,dall⟩ := Ty.collectParams_step m.2.1
    obtain ⟨zs,af,fall⟩ := Ty.collectParams_step m.2.2
    obtain ⟨hs,de,fe⟩ := (readStep rs u xs ys zs).mpr ⟨ah,ad,af⟩
    subst ys
    subst zs
    exact ⟨xs,hs,fun v n => by simp [kept,hall v n,dall v n,fall v n]⟩

private theorem layouts_all (rs : List Record) (roots : List Ty) :
    (∃ types cycle, Vive.Analysis.Postorder.ofRoots roots (ParamStep.children (snapshot rs)) = .ok (types,cycle)) ↔
      ∀ t ∈ roots, admitsSnapshot rs t := by
  rw [Vive.Analysis.Postorder.admits]
  constructor
  · rintro ⟨all,seed,closed⟩ t member
    apply Ty.collectParams_iff.mpr
    apply admits_iff_finite_solution.mpr
    exact ⟨all,by simpa using seed member,closed⟩
  · induction roots with
    | nil => exact fun _ => ⟨[],by simp,by simp [Vive.Analysis.Postorder.Closed]⟩
    | cons t ts ih =>
      intro every
      obtain ⟨head,member,first⟩ := admits_iff_finite_solution.mp (Ty.collectParams_iff.mp (every t (by simp)))
      obtain ⟨rest,seed,more⟩ := ih (fun u hu => every u (by simp [hu]))
      refine ⟨head ++ rest,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | after
        · exact List.mem_append_left _ (member _ (by simp))
        · exact List.mem_append_right _ (seed after)
      · intro u hu
        rcases List.mem_append.mp hu with a | b
        · obtain ⟨xs,ok,sub⟩ := first u a
          exact ⟨xs,ok,fun _ x => List.mem_append_left _ (sub _ x)⟩
        · obtain ⟨xs,ok,sub⟩ := more u b
          exact ⟨xs,ok,fun _ x => List.mem_append_right _ (sub x)⟩

/-- A binding inventory succeeds exactly when every root is an admitted
    snapshot under the selected construction or matching permissions. -/
theorem layouts_iff (rs : List Record) (input : Bool) (roots : List Ty) :
    (∃ types, Native.BorrowedABI.Values.layouts rs input roots = .ok types) ↔
      ∀ t ∈ roots, admitsSnapshot (snapshotRecords rs input) t := by
  cases roots with
  | nil =>
    constructor
    · simp
    · exact fun _ => ⟨[],rfl⟩
  | cons t ts =>
    rw [← layouts_all]
    simp only [Native.BorrowedABI.Values.layouts,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,snapshot]
    cases Vive.Analysis.Postorder.ofRoots (t::ts)
      (ParamStep.children (headerStep (snapshotRecords rs input) false true)) with
    | error _ => simp
    | ok pair => exact ⟨fun _ => ⟨pair.1,pair.2,rfl⟩,fun _ => ⟨pair.1,rfl⟩⟩

/-- Sharing visits preserves the order of the roots that need owners. -/
theorem ownerRoots_eq (rs : List Record) (roots : List Ty) :
    ownerRoots rs roots = roots.filter (!admitsSnapshot rs ·) := by
  let next := ParamStep.children (headerStep rs false (snapshot := true))
  let add := ownerRoots.visit rs
  have every (ts : List Ty) :
      let result := ts.foldr add ({}, [])
      Closed next result.1 ∧ result.2 = ts.filter (!admitsSnapshot rs ·) := by
    induction ts with
    | nil => simp [Closed]
    | cons t ts ih =>
      simp only [List.foldr_cons,List.filter_cons]
      let st := ts.foldr add ({},[])
      change Closed next st.1 ∧ st.2 = _ at ih
      change Closed next (add t st).1 ∧ (add t st).2 = _
      have knows : (∃ cache, extendFromRoots [t] next st.1 = .ok cache) ↔ admitsSnapshot rs t :=
        (extendFromRoots_iff ih.1).trans Ty.collectParams_iff.symm
      cases hit : extendFromRoots [t] next st.1 with
      | error _ =>
        have no : ¬ admitsSnapshot rs t := by rw [← knows];simp [hit]
        simp [add,ownerRoots.visit,next,hit,no,ih]
      | ok more =>
        have ok := knows.mp ⟨_,hit⟩
        have valid := (extendFromRoots_closed ih.1 hit).1
        simp [add,ownerRoots.visit,next,hit,ok,ih,valid]
  exact (every roots).2

/-- Linked packages select the same private disposer dependencies in order. -/
theorem privateOwners_eq (rs : List Record) (types : List Ty) :
    Native.HostABI.Snapshot.privateOwners rs types =
      types.eraseDups.filter (fun t => Foreign.privateObject (findDecl? rs Record.name) t && !admitsSnapshot rs t) := by
  rw [Native.HostABI.Snapshot.privateOwners,ownerRoots_eq,List.filter_filter]
  apply List.filter_congr
  intro t _
  exact Bool.and_comm ..

private theorem empty_at (step : Ty → Option ParamStep) (mem : t ∈ roots)
    (group : (collectFromRoots roots step ParamStep.expand ParamStep.names).toOption = some []) :
    t.collectParams step = some [] := by
  have collected : collectFromRoots roots step ParamStep.expand ParamStep.names = .ok [] := by
    cases h : collectFromRoots roots step ParamStep.expand ParamStep.names <;> simp_all [Except.toOption]
  obtain ⟨xs,many,names⟩ := collectFromRoots_ok.mp collected
  change reachableFromRoots roots (ParamStep.children step) = .ok xs at many
  have empty : ∀ x ∈ xs, ParamStep.parameters step x = [] := List.flatMap_eq_nil_iff.mp names.symm
  obtain ⟨_,reach,closed⟩ := reachableFromRoots_exact many
  have seen := (reach _).mpr (.root mem)
  obtain ⟨ys,read⟩ := (admits_iff_finite_solution (roots := [t])).mpr ⟨xs,by simpa using seen,closed⟩
  have inside : ys ⊆ xs := by
    intro u hu
    have path := ((reachableFromRoots_exact read).2.1 _).mp hu
    apply (reach _).mpr
    clear hu
    induction path with
    | root h => cases List.mem_singleton.mp h; exact .root mem
    | step _ called child ih => exact .step ih called child
  have done_ : ys.flatMap (ParamStep.parameters step) = [] :=
    List.flatMap_eq_nil_iff.mpr fun u hu => empty u (inside hu)
  unfold Ty.collectParams
  rw [ParamStep.collected]
  cases h : step t with
  | none =>
    obtain ⟨_,ok,_⟩ := closed _ seen
    simp [ParamStep.children,h] at ok
  | some s =>
    cases s
    case done => simpa [ParamStep.parameters,h] using empty t seen
    all_goals simp [read,done_,Except.toOption] <;> rfl

/-- C owner admission preserves the first refusal as well as all successes. -/
theorem checkOwners_eq (rs : List Record) (roots : List Ty) :
    Foreign.checkOwners rs roots = roots.forM (fun t =>
      unless admitsOwner rs t do throw (ownerRefusal rs t)) := by
  unfold Foreign.checkOwners
  dsimp only
  split
  · rename_i group
    simp only [ownerRules,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at group
    obtain ⟨_,layout,transfer,drop⟩ := group
    symm
    apply Result.forM_ok_iff.mpr
    intro t mem
    have yes : admitsOwner rs t := by
      simp [admitsOwner,headerValue,Ty.dropParams,empty_at _ mem layout,
        empty_at _ mem transfer,empty_at _ mem drop]
    simp [yes];rfl
  · rfl

end ViveProofs.Cost.NativeLayout
