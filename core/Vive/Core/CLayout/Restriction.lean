-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.HostObjects
import Vive.Analysis.Postorder.Transport
import Vive.HostView.Schema.Selection

/-! A record projection preserving each required nominal keeps the
    entire successful postorder, including its layout identifiers. -/
namespace Vive.Core.Native.Layout
open Ty (inlineFields)
open HostView.Schema (select find_select find_omitted)
open Analysis.Postorder (ofRoots transfer)
open Analysis.Reachable (admits_iff_finite_solution)

noncomputable def restrict (p : Checked) (keep : String → Prop) : Checked :=
  {p with records := select p.records keep}

theorem Required.within (use_ : Required rs subset t) (covered : ∀ x ∈ subset, Required rs roots x) :
    Required rs roots t := by
  induction use_ with
  | root h => exact covered _ h
  | child _ m ih => exact .child ih m

theorem Resolved.part (h : Resolved p roots) (covered : ∀ x ∈ subset, Required p.records roots x) :
    Resolved p subset := by
  obtain ⟨ts,c,ok⟩ := Analysis.Postorder.admits.mpr h
  have v := reachableTypes_exact (reachableTypes_order.mpr ⟨_,ok⟩)
  exact ⟨ts,fun _ m => v.required.mpr (covered _ m),v.closed⟩

private theorem branches (ok : ParamStep.children (inlineFields rs) t = .ok cs) :
    ∃ ds, ParamStep.children (inlineFields (select rs keep)) t = .ok ds ∧ ds ⊆ cs := by
  cases t <;> try exact ⟨cs,ok,fun _ h => h⟩
  rename_i n args
  by_cases h : keep n
  · have same : inlineFields (select rs keep) (.named n args) = inlineFields rs (.named n args) := by
      simp [inlineFields,find_select h]
    exact ⟨cs,by simpa [ParamStep.children,same] using ok,fun _ h => h⟩
  · exact ⟨[],by simp [ParamStep.children,inlineFields,find_omitted h],by simp⟩

private theorem plain (ok : Ty.embedsHostOwned rs t = false) : Ty.embedsHostOwned (select rs keep) t = false := by
  simp only [Ty.embedsHostOwned,List.findM?_id] at ok ⊢
  by_cases h : !t.isScalar && ((select rs keep).find? (·.isHostOwned)).isSome
  case neg => simp only [Bool.eq_false_iff.mpr h,Bool.false_and]
  rw [Bool.and_eq_true] at h
  obtain ⟨r,m,host⟩ := List.find?_isSome.mp h.2
  have orig : (rs.find? (·.isHostOwned)).isSome :=
    List.find?_isSome.mpr ⟨r,(HostView.Schema.mem_select.mp m).1,host⟩
  simp only [h.1,orig,h.2,Bool.true_and] at ok ⊢
  have some_ (v : Option (List String)) : v.isNone = false ↔ v.isSome = true := by cases v <;> simp
  have input := (some_ _).mp ok
  have out : (t.collectParams (inlineFields (select rs keep))).isSome := by
    obtain ⟨ts,seed,closed⟩ := admits_iff_finite_solution.mp (Ty.collectParams_iff.mp input)
    refine Ty.collectParams_iff.mpr (admits_iff_finite_solution.mpr ⟨ts,seed,?_⟩)
    intro x h
    obtain ⟨cs,look,covered⟩ := closed x h
    obtain ⟨ds,found,sub⟩ := branches look
    exact ⟨ds,found,fun _ m => covered _ (sub m)⟩
  exact (some_ _).mpr out

def Covers (rs : List Record) (roots : List Ty) (keep : String → Prop) :=
  ∀ n args, Required rs roots (.named n args) → keep n

theorem dependencies (ok : typeDependencies p t = .ok ts)
    (h : ∀ n args, t = .named n args → keep n) :
    typeDependencies (restrict p keep) t = .ok ts := by
  cases t <;> try exact ok
  rename_i n args
  obtain ⟨r,lookup,allowed⟩ := represented.mp ⟨ts,ok⟩
  have hit := (find_select (h n args rfl)).trans lookup
  cases own : r.isHostOwned
  · simp only [own,Bool.false_eq_true,if_false] at allowed
    have old : (r.fieldsAt args).any (fun f => f.ty.embedsHostOwned p.records) = false :=
      List.any_eq_false.mpr fun _ m => Bool.eq_false_iff.mp (allowed _ m)
    have new_ : (r.fieldsAt args).any (fun f => f.ty.embedsHostOwned (select p.records keep)) = false :=
      List.any_eq_false.mpr fun _ m => Bool.eq_false_iff.mp (plain (allowed _ m))
    simpa [typeDependencies,recordDependencies,lookup,restrict,hit,own,old,new_,bind,Except.bind,pure,Except.pure] using ok
  · simpa [typeDependencies,recordDependencies,lookup,restrict,hit,own] using ok

theorem order_select (ok : ofRoots roots (typeDependencies p) = .ok (ts,c))
    (keep_ : Covers p.records roots keep) :
    ofRoots roots (typeDependencies (restrict p keep)) = .ok (ts,c) := by
  have v := reachableTypes_exact (reachableTypes_order.mpr ⟨_,ok⟩)
  apply Analysis.Postorder.transfer ok
  intro t m ys read
  apply dependencies read
  intro n args eq
  exact keep_ n args (eq ▸ v.required.mp m)

theorem types_select (ok : reachableTypes p roots = .ok ts) (keep_ : Covers p.records roots keep) :
    reachableTypes (restrict p keep) roots = .ok ts := by
  obtain ⟨c,run⟩ := reachableTypes_order.mp ok
  exact reachableTypes_order.mpr ⟨c,order_select run keep_⟩

theorem required_select (ok : Resolved p roots) (keep_ : Covers p.records roots keep) :
    Required (select p.records keep) roots t ↔ Required p.records roots t := by
  obtain ⟨ts,scan⟩ := reachableTypes_iff.mpr ok
  exact (reachableTypes_exact (types_select scan keep_)).required.symm.trans (reachableTypes_exact scan).required

private theorem declarations_select (run : ofRoots roots (typeDependencies p) = .ok (ts,c))
    (kept : Covers p.records roots keep) :
    ∃ ds flag, ofRoots ts (declarationDependencies p) = .ok (ds,flag) ∧
      ofRoots ts (declarationDependencies (restrict p keep)) = .ok (ds,flag) := by
  have v := reachableTypes_exact (reachableTypes_order.mpr ⟨_,run⟩)
  have vs : Analysis.Postorder.Closed (declarationDependencies p) ts := by
    intro x hx
    unfold declarationDependencies
    split
    · exact ⟨[],rfl,by simp⟩
    split <;> first | exact v.closed _ hx | exact ⟨[],rfl,by simp⟩
  obtain ⟨ds,d,sorted⟩ := Analysis.Postorder.admits.mpr ⟨ts,fun _ h => h,vs⟩
  have inside : ds ⊆ ts := by
    intro x hx
    have path := ((Analysis.Postorder.inventory sorted).2.1 x).mp hx
    clear hx
    induction path with
    | root m => exact m
    | step _ got m ih => exact vs.contains ih ⟨_,got,m⟩
  refine ⟨ds,d,sorted,Analysis.Postorder.transfer sorted ?_⟩
  intro t h ys read
  have eq : typeDependencies (restrict p keep) t = typeDependencies p t := by
    obtain ⟨_,ok,_⟩ := v.closed _ (inside h)
    exact (dependencies ok fun n args same => kept _ _ (same ▸ v.required.mp (inside h))).trans ok.symm
  have catalog (e : Ty) (mem : e ∈ ts) :
      Foreign.isInterface (restrict p keep).findRecord? e = Foreign.isInterface p.findRecord? e := by
    cases e <;> try rfl
    simp only [Foreign.isInterface, Checked.findRecord?_eq, restrict, find_select (kept _ _ (v.required.mp mem))]
  have loan : Foreign.sharedInterface (restrict p keep).findRecord? t = Foreign.sharedInterface p.findRecord? t := by
    cases t <;> try rfl
    all_goals exact catalog _ (v.closed.contains (inside h) ⟨_,rfl,List.mem_cons_self⟩)
  unfold declarationDependencies at read ⊢
  rw [eq, loan]
  exact read

theorem make_select (ok : Resolved p roots) (keep_ : Covers p.records roots keep) :
    make (restrict p keep) roots =
      (make p roots).map (fun l => fromTypes (restrict p keep) l.types l.recursiveDrops) := by
  obtain ⟨ts,c,run⟩ := Analysis.Postorder.admits.mpr ok
  have subset := order_select run keep_
  simp only [make,run,subset]
  cases c
  · rfl
  · obtain ⟨ds,d,orig,copy⟩ := declarations_select run keep_
    simp only [bind,Except.bind,orig,copy,if_true]
    cases d <;> rfl

end Vive.Core.Native.Layout
