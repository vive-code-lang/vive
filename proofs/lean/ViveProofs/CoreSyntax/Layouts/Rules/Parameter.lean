-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Layouts
import ViveProofs.CoreSyntax.Layouts.Rules.Deduction

/-! Source-level inference at the original module, declaration and
    parameter positions. A bare formal without typed exits triggers
    inference. Under consistency, its inferred type is exactly the
    one given by the source deduction rules. -/
namespace ViveProofs.CoreSyntax.Layouts.Rules
open Vive.Frontend.Layouts
open Vive.Source (Module Formal Procedure Field Declaration)

structure Address where
  moduleId : Nat
  decl : Nat
  index : Nat

def Parameter (ms : List Module) (a : Address) (key : SlotId) (f : Formal) :=
  ∃ m d p, ms[a.moduleId]? = some m ∧ m.declarations[a.decl]? = some d ∧ d.procedure = some p ∧
    p.frame.entry[a.index]? = some (.slot f) ∧ key = ((m.file.getD "",Index.stem p.name),f.name)

def Hole (ms : List Module) (a : Address) (key : SlotId) (f : Formal) :=
  ∃ m d p, ms[a.moduleId]? = some m ∧ m.declarations[a.decl]? = some d ∧ d.procedure = some p ∧
    p.frame.entry[a.index]? = some (.slot f) ∧ key = ((m.file.getD "",Index.stem p.name),f.name) ∧
    f.type = none ∧ ∀ ty, ¬Index.Result p.frame f.name ty

theorem Parameter.unique (x : Parameter ms a k f) (y : Parameter ms a k g) : f = g := by
  obtain ⟨m,d,p,hm,hd,hp,hf,_⟩ := x
  obtain ⟨m',d',p',hm',hd',hp',hf',_⟩ := y
  cases Option.some.inj (hm.symm.trans hm')
  cases Option.some.inj (hd.symm.trans hd')
  cases Option.some.inj (hp.symm.trans hp')
  exact Field.slot.inj (Option.some.inj (hf.symm.trans hf'))

theorem Hole.parameter (hole : Hole ms a k f) : Parameter ms a k f := by
  obtain ⟨m,d,p,hm,hd,hp,hf,id,_⟩ := hole
  exact ⟨m,d,p,hm,hd,hp,hf,id⟩

theorem Hole.active (hole : Hole ms a k f) : infer ms = ms.map (annotated (collectFacts ms)) := by
  obtain ⟨m,d,p,hm,hd,hp,hf,_,bare,none_⟩ := hole
  unfold infer Vive.Frontend.Layouts.annotations
  have empty : p.frame.resultType f.name = none := by
    cases x : p.frame.resultType f.name
    · rfl
    · exact False.elim (none_ _ (Index.result_iff.mp x))
  rw [if_pos]
  refine List.any_eq_true.mpr ⟨m,List.mem_of_getElem? hm,?_⟩
  rw [←Array.any_toList]
  refine List.any_eq_true.mpr ⟨d,List.mem_of_getElem? (by simpa using hd),?_⟩
  rw [hp]
  exact List.any_eq_true.mpr ⟨Field.slot f,List.mem_of_getElem? hf,
    by simp [Vive.Source.Signature.declaredType,bare,empty]⟩

private theorem mapped (source : Parameter ms a key f) (facts : Facts) :
    Parameter (ms.map (annotated facts)) a key {f with type := f.type.or facts[key]?} := by
  obtain ⟨m,d,p,hm,hd,hp,hf,rfl⟩ := source
  let path := m.file.getD ""
  let site := siteOf path p.name
  let assigned := {p with frame := {p.frame with entry := p.frame.entry.map (annotateField facts site)}}
  refine ⟨annotated facts m,annotate facts path d,assigned,?_,?_,?_,?_,rfl⟩
  · simp [hm]
  · simp [annotated,path,hd]
  · simp [annotate,hp,assigned,site]
  · simp [assigned,hf,annotateField,site,Index.siteOf_eq,path]
    cases f.type <;> rfl

theorem parameter (before : Parameter ms a key f) :
    ∃ g, Parameter (infer ms) a key g ∧
      (g = f ∨ ∃ ty, f.type = none ∧ Deduces ms (key,ty) ∧ g = {f with type := some ty}) := by
  unfold infer Vive.Frontend.Layouts.annotations
  split
  · refine ⟨_,mapped before _,?_⟩
    cases t : f.type
    · cases u : (collectFacts ms)[key]?
      · left; simp; rw [←t]
      · exact .inr ⟨_,rfl,deduced u,rfl⟩
    · left; simp; rw [←t]
  · exact ⟨_,before,.inl rfl⟩

theorem inferred (hole : Hole ms a key f) :
    Parameter (infer ms) a key {f with type := (collectFacts ms)[key]?} := by
  rw [hole.active]
  have after := mapped hole.parameter (collectFacts ms)
  obtain ⟨_,_,_,_,_,_,_,_,bare,_⟩ := hole
  simpa [bare] using after

theorem inferred_iff (hole : Hole ms a key f) (ok : Consistent ms) :
    Parameter (infer ms) a key {f with type := some ty} ↔ Deduces ms (key,ty) := by
  rw [←collect_iff ok]
  constructor
  · intro output
    exact congrArg Formal.type ((inferred hole).unique output)
  · intro fact
    rw [←fact]
    exact inferred hole

theorem hole_stays_bare (closed : Isolated ms component) (bare : Ungrounded ms component)
    (m : component k) (hole : Hole ms a k f) : Parameter (infer ms) a k f := by
  have val := inferred hole
  obtain ⟨_,_,_,_,_,_,_,_,none_,_⟩ := hole
  rw [ungrounded closed bare m,←none_] at val
  exact val

theorem physical (plain : frames ms = .ok []) (off : Vive.Frontend.Layouts.usesGroups ms = false) : Vive.Frontend.Layouts.resolve ms = .ok (infer ms) := by
  simp [Vive.Frontend.Layouts.resolve,Vive.Frontend.Layouts.withLayouts,plain,off,pure,Except.pure,bind,Except.bind]

theorem resolved_iff (plain : frames ms = .ok []) (off : Vive.Frontend.Layouts.usesGroups ms = false) (hole : Hole ms a key f) (ok : Consistent ms) :
    (∃ ns, Vive.Frontend.Layouts.resolve ms = .ok ns ∧ Parameter ns a key {f with type := some ty}) ↔ Deduces ms (key,ty) := by
  simp [physical plain off,inferred_iff hole ok]

end ViveProofs.CoreSyntax.Layouts.Rules
