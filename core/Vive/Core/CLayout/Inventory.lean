-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.Types
import Vive.Analysis.Postorder.Cycles

/-! A C layout must resolve every transitively needed type. Only
    dependencies of declarations themselves impose an order on
    the C definitions. Cycles through a descriptor use recursive
    destruction and can still have a valid declaration order. -/
namespace Vive.Core.Native.Layout
open Analysis.Postorder
open Analysis.Reachable (Reach)

abbrev Needs (p : Checked) (roots : List Ty) := Reach roots (typeDependencies p)
abbrev Resolved (p : Checked) (roots : List Ty) := Finite roots (typeDependencies p)
abbrev Recursive (p : Checked) (roots : List Ty) := Cycle roots (typeDependencies p)

def InlineCycle (p : Checked) (roots : List Ty) :=
  ∃ t, Needs p roots t ∧ Path (declarationDependencies p) t t

def Admissible (p : Checked) (roots : List Ty) := Resolved p roots ∧ ¬InlineCycle p roots

structure Inventory (p : Checked) (roots types : List Ty) : Prop where
  distinct : types.Nodup
  needed : ∀ t, t ∈ types ↔ Needs p roots t
  closed : Closed (typeDependencies p) types

theorem reachableTypes_order : reachableTypes p roots = .ok ts ↔
    ∃ c, ofRoots roots (typeDependencies p) = .ok (ts,c) := by
  unfold reachableTypes
  cases h : ofRoots roots (typeDependencies p)
  · simp [bind,Except.bind]
  · rename_i pair
    cases pair
    simp [bind,Except.bind,pure,Except.pure]

theorem reachableTypes_iff : (∃ ts, reachableTypes p roots = .ok ts) ↔ Resolved p roots := by
  simp only [reachableTypes_order,Resolved,admits]

private theorem full (ran : ofRoots roots (typeDependencies p) = .ok (ts,c)) : Inventory p roots ts :=
  let facts := inventory ran
  ⟨facts.1,facts.2.1,facts.2.2⟩

theorem reachableTypes_exact (ran : reachableTypes p roots = .ok ts) : Inventory p roots ts := by
  obtain ⟨_,ok⟩ := reachableTypes_order.mp ran
  exact full ok

private theorem edge (h : Edge (declarationDependencies p) x y) : Edge (typeDependencies p) x y := by
  unfold Edge declarationDependencies at h
  split at h
  · simp at h
  next =>
    split at h <;> first | exact h | simp at h

private theorem internal (h : InlineCycle p roots) : Recursive p roots := by
  obtain ⟨t,reach,loop⟩ := h
  refine ⟨t,reach,?_⟩
  have lift {x y} (h : Path (declarationDependencies p) x y) : Path (typeDependencies p) x y := by
    induction h with
    | edge e => exact .edge (edge e)
    | step _ e ih => exact .step ih (edge e)
  exact lift loop

private theorem Inventory.declarations (s : Inventory p roots ts) : Closed (declarationDependencies p) ts := by
  intro x hx
  unfold declarationDependencies
  split
  · exact ⟨[],rfl,by simp⟩
  split <;> first | exact s.closed _ hx | exact ⟨[],rfl,by simp⟩

private theorem Inventory.same (s : Inventory p roots ts) :
    Reach ts (declarationDependencies p) x ↔ x ∈ ts := by
  refine ⟨fun h => ?_,.root⟩
  induction h with
  | root hx => exact hx
  | step _ ok m ih => exact s.declarations.contains ih ⟨_,ok,m⟩

private theorem Inventory.cycle (s : Inventory p roots ts) :
    Cycle ts (declarationDependencies p) ↔ InlineCycle p roots := by
  simp only [Cycle,InlineCycle,s.same,s.needed]

private theorem Inventory.reorder (s : Inventory p roots ts) (run : ofRoots ts (declarationDependencies p) = .ok (ds,c)) :
    Inventory p roots ds := by
  obtain ⟨nd,member,_⟩ := inventory run
  have same (t) := (member t).trans s.same
  refine ⟨nd,fun t => (same t).trans (s.needed t),?_⟩
  intro x hx
  obtain ⟨ys,got,inside⟩ := s.closed x ((same x).mp hx)
  exact ⟨ys,got,fun _ h => (same _).mpr (inside h)⟩

inductive Assembly (p : Checked) (roots : List Ty) : Layout → Prop where
  | simple (scan : ofRoots roots (typeDependencies p) = .ok (ts,false)) :
      Assembly p roots (fromTypes p ts false)
  | recursive (scan : ofRoots roots (typeDependencies p) = .ok (ts,true))
      (order : ofRoots ts (declarationDependencies p) = .ok (ds,false)) :
      Assembly p roots (fromTypes p ds true)

private theorem built : make p roots = .ok l ↔ Assembly p roots l := by
  constructor
  · intro h
    unfold make at h
    cases first : ofRoots roots (typeDependencies p)
    · simp [first,bind,Except.bind] at h
    · rename_i pair
      obtain ⟨ts,flag⟩ := pair
      cases flag
      · simp [first,bind,Except.bind,pure,Except.pure] at h
        subst l; exact .simple first
      · cases second : ofRoots ts (declarationDependencies p)
        · simp [first,second,bind,Except.bind] at h
        · rename_i pair
          obtain ⟨ds,loop⟩ := pair
          cases loop
          · simp [first,second,bind,Except.bind,pure,Except.pure] at h
            subst l; exact .recursive first second
          · simp [first,second,bind,Except.bind,throw,throwThe] at h
  · intro h
    cases h with
    | simple ok => simp [make,ok,bind,Except.bind,pure,Except.pure]
    | recursive ok ready => simp [make,ok,ready,bind,Except.bind,pure,Except.pure]

structure Definitions (p : Checked) (roots : List Ty) (l : Layout) : Prop where
  inventory : Inventory p roots l.types
  earlier : Ordered (declarationDependencies p) l.types
  recursive : l.recursiveDrops ↔ Recursive p roots
  assembled : l = fromTypes p l.types l.recursiveDrops

theorem make_exact (ok : make p roots = .ok l) : Definitions p roots l := by
  cases built.mp ok with
  | simple run =>
    refine ⟨full run,?_,cycle_iff run,rfl⟩
    exact fun t h y e => (ordered_iff run).mpr rfl t h y (edge e)
  | recursive run sorted =>
    exact ⟨(full run).reorder sorted,(ordered_iff sorted).mpr rfl,cycle_iff run,rfl⟩

theorem make_iff : (∃ l, make p roots = .ok l) ↔ Admissible p roots := by
  constructor
  · rintro ⟨l,ok⟩
    have facts := make_exact ok
    refine ⟨⟨l.types,fun _ h => (facts.inventory.needed _).mpr (.root h),facts.inventory.closed⟩,?_⟩
    rintro ⟨t,reach,loop⟩
    have mem := (facts.inventory.needed t).mpr reach
    exact Nat.lt_irrefl _ (facts.earlier.descends facts.inventory.declarations mem loop).2
  · rintro ⟨finite,acyclic⟩
    obtain ⟨ts,c,scan⟩ := admits.mpr finite
    cases c
    · exact ⟨_,built.mpr (.simple scan)⟩
    · have s := full scan
      obtain ⟨ds,d,sorted⟩ := admits.mpr ⟨ts,fun _ h => h,s.declarations⟩
      have clear : d = false := Bool.eq_false_iff.mpr (mt ((cycle_iff sorted).trans s.cycle).mp acyclic)
      cases clear
      exact ⟨_,built.mpr (.recursive scan sorted)⟩

theorem inline_error (ready : Resolved p roots) :
    make p roots = .error "recursive inline native layout" ↔ InlineCycle p roots := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    obtain ⟨l,ok⟩ := make_iff.mpr ⟨ready,no⟩
    rw [ok] at h; cases h
  · intro h
    obtain ⟨ts,c,scan⟩ := admits.mpr ready
    have cyc := (cycle_iff scan).mpr (internal h)
    have s := full scan
    obtain ⟨ds,d,sorted⟩ := admits.mpr ⟨ts,fun _ h => h,s.declarations⟩
    have loop := (cycle_iff sorted).mpr (s.cycle.mpr h)
    cases cyc; cases loop
    simp [make,scan,sorted,bind,Except.bind,throw,throwThe]

end Vive.Core.Native.Layout
