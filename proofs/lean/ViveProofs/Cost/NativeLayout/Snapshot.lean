-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign.Storage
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

end ViveProofs.Cost.NativeLayout
