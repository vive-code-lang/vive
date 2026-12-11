-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Export.Selection
import Vive.Core.Result

/-! A successful product carries the selected reason through frame emission and rendering. -/
namespace ViveProofs.Cost.Export

open Vive Vive.Source Vive.Surface.Export

open Surface.CallPlan (Mode)

def requested (symbol : Option String) := symbol.getD "surface_export"

def Available (i : Input) (g : Graph) (symbol : Option String) :=
  let n := requested symbol
  Identifier.valid n ∧ ¬(i.reserved.contains n ∧ (i.hostSchemas ∨ symbol.isSome)) ∧
    ¬((symbol.isSome ∧ i.authored.any (!·.contains n)) ∧ g.decls.contains n)

private theorem gated (v a b : Bool) (x y z value n : String) :
    (if !v then Except.error x else if a then .error y else if b then .error z else .ok value) = .ok n ↔
    (v ∧ ¬a ∧ ¬b) ∧ n = value := by
  cases v <;> cases a <;> cases b <;> simp [eq_comm]

theorem allowed (i g sym n) : outputName i g sym = .ok n ↔ Available i g sym ∧ n = requested sym := by
  rw [outputName,gated]
  simp only [Available,requested,Bool.and_eq_true,Bool.or_eq_true]

theorem reported (m : Mode) (reason : Reason) :
    (reason.report m graph entry).isSome ↔ m = .auto ∨ reason.selected ≠ m := by
  unfold Reason.report
  cases reason <;> cases m <;> simp [Reason.selected] <;> decide

theorem rendered (entry ds report labels) :
    (render entry ds report labels).entry = entry ∧
    (render entry ds report labels).declarations = ds ∧ (render entry ds report labels).selection = report := by
  unfold render
  simp only [Id.run,bind,pure]
  split <;> exact ⟨rfl,rfl,rfl⟩

def Emitted (i : Input) (g : Graph) (m : Mode) (sym : Option String) (why : Reason) (product : Product) :=
  let n := requested sym
  ∃ decls, emitPlan i g n sym.isSome why.selected (why.foldLeaves m) = .ok decls ∧
    product = render n decls (why.report m g.source i.entry) i.sourceFiles

theorem produces_iff (i : Input) (m : Mode) (sym : Option String) (product : Product) :
    produce i m sym = .ok product ↔ ∃ g why, Prepared i g ∧ Available i g sym ∧ Planned i g m why ∧ Emitted i g m sym why product := by
  simp only [produce, Graph.callable, bind_assoc, pure_bind]
  constructor
  · intro ok
    obtain ⟨g,ready,ok⟩ := Core.Result.bind_ok ok
    obtain ⟨name,eligible,ok⟩ := Core.Result.bind_ok ok
    obtain ⟨ds,done,out⟩ := Core.Result.bind_ok ok
    obtain ⟨valid,rfl⟩ := (allowed ..).mp eligible
    have prep := (prepares _ _).mp ready
    exact ⟨g,_,prep,valid,(selection prep m _).mp rfl,ds,done,(Except.ok.inj out).symm⟩
  rintro ⟨g,why,prep,valid,chosen,ds,written,rfl⟩
  have got := (prepares i g).mpr prep
  have name := (allowed i g sym (requested sym)).mpr ⟨valid,rfl⟩
  have same := (selection prep m why).mpr chosen
  simp only [got,name,same,written,bind,Except.bind,pure,Except.pure]

theorem first_overflow (h : Prepared i g) (reason : choose g i.entry mode = .inlineLimit) :
    Overflow g.decls (nameOf g.root) g.physical.order.toList := by
  have fail := ((selection h mode .inlineLimit).mp reason).2.2.2
  rw [Budget,←estimates_iff] at fail
  apply overflow_iff.mp
  cases e : estimates g.decls (nameOf g.root) g.physical.order
  · rfl
  simp [e] at fail

def Leaf (calls : Surface.CallPlan.Calls) (entry name : String) :=
  CallPlan.Reaches calls entry name ∧ CallPlan.children calls name = [] ∧
    Worklist.weight (CallPlan.multiplicity calls name) (Surface.CallPlan.analyze calls entry).order.toList = 1

theorem order (p : Prepared i g) (n : String) :
    n ∈ emissionOrder i g ↔ CallPlan.Reaches (physicalCalls i) i.entry n := by
  rw [←CallPlan.reachable]
  by_cases same : n = i.entry
  · subst n; exact iff_of_true List.mem_cons_self CallPlan.root
  simp [emissionOrder,p.physical,same]

private theorem ready_fold (p : Prepared i g) (fold : (choose g i.entry m).foldLeaves m) :
    g.physical.recursive = false ∧ g.source.recursive = false := by
  obtain ⟨_,h⟩ := (folding _ _).mp fold
  have both : ¬Loop i := by
    rcases h with limit | limit <;> exact ((selection p m _).mp limit).2.1
  have := mt p.loop.mp both
  simpa using this

private theorem covered (p : Prepared i g) (m : Mode) (n : String) :
    let f := (choose g i.entry m).foldLeaves m
    (f && g.source.foldLeaf n && g.physical.foldLeaf n) ↔ f ∧ Leaf (authored i) i.entry n ∧ Leaf (physicalCalls i) i.entry n := by
  dsimp only
  by_cases flag : (choose g i.entry m).foldLeaves m
  · obtain ⟨a,b⟩ := ready_fold p flag
    rw [p.physical] at a
    rw [p.source] at b
    simp only [flag,Bool.true_and,Bool.and_eq_true,p.physical,p.source,CallPlan.fold_leaf a,CallPlan.fold_leaf b,Leaf,true_and]
  simp [Bool.eq_false_iff.mpr flag]

abbrev candidates (i : Input) (g : Graph) (m : Mode) :=
  let r := choose g i.entry m
  inlineCandidates i g r.selected (r.foldLeaves m) (emissionOrder i g)

theorem candidates_iff (p : Prepared i g) (m : Mode) (n : String) :
    let why := choose g i.entry m
    n ∈ candidates i g m ↔ CallPlan.Reaches (physicalCalls i) i.entry n ∧ n ≠ i.entry ∧
      i.authored.all (·.contains n) ∧ (why = .withinBudget ∨
        (m = .auto ∧ (why = .expansionLimit ∨ why = .inlineLimit)) ∧ Leaf (authored i) i.entry n ∧ Leaf (physicalCalls i) i.entry n) := by
  have inline_ (r : Reason) : (r.selected == .inline) ↔ r = .withinBudget := by cases r <;> simp [Reason.selected] <;> decide
  simp only [candidates,inlineCandidates,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList,
    List.contains_iff_mem,List.mem_filter,order p,Bool.or_eq_true,inline_,covered p,folding,Bool.and_eq_true,bne_iff_ne,and_assoc]

end ViveProofs.Cost.Export
