-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.NativeLayout.Separate
import ViveProofs.Cost.NativeLayout.Edges
import Vive.Core.KeyLower.Provenance
import Vive.Compiler.Load

/-! C layout construction for a lexical graph and its selected workers. Source declaration forms and the checked vtable slots eliminate all cycles of native declaration requirements. -/
namespace ViveProofs.Cost.NativeLayout

open Vive.Core Vive.Core.Native

structure Profile (rs : List Record) : Prop where
  growth : Typing.Nominals.Admitted rs
  layouts : Inline.Layouts rs
  slots : Interfaces rs
  products : Separate rs

theorem Profile.acyclic (h : Profile p.records) (t : Ty) : ¬ Vive.Analysis.Postorder.Path (declarationDependencies p) t t :=
  Vive.Analysis.Postorder.acyclic (accessible h.products h.layouts h.slots t)

theorem Profile.make_iff (h : Profile p.records) (roots : List Ty) :
    (∃ layout, Layout.make p roots = .ok layout) ↔ Layout.Complete p.records roots := by
  rw [Layout.make_iff,Layout.Admissible,Layout.complete h.growth]
  exact ⟨And.left,fun defined_=>⟨defined_,fun ⟨t,_,cycle⟩=>h.acyclic t cycle⟩⟩

theorem Profile.declared (run : Check.checkDeclarations p locals mode = .ok rs) (lex : Separate p.records) : Profile rs :=
  ⟨Check.records_admitted run,Inline.declarations run,NativeLayout.declared run,lex.perm (Check.declaration_records run)⟩

theorem Profile.prepared (run : Admission.prepareBindings p mode deps memo excluded = .ok unit) (lex : Separate p.records) :
    Profile unit.checked.records := by
  obtain ⟨_,_,same,_,check_⟩ := Admission.prepared_records run
  exact .declared check_ (same.symm ▸ lex)

theorem Profile.checked (run : check raw = .ok p) (lex : Separate raw.records) : Profile p.records := by
  obtain ⟨_,ready,rfl⟩ := check_prepared run
  exact .prepared ready lex

theorem Profile.rechecked {img : KeyLower.ConcreteImage} (h : Separate img.program.records) (run : img.recheck = .ok p) :
    Profile p.records := by
  obtain ⟨_,ready,rfl⟩ := img.recheck_prepared run
  exact .prepared ready h

theorem Profile.lowered (h : Profile p.records) (run : KeyLower.lowerInstances p entry all keep extra layout = .ok result) :
    Profile result.1.records := by
  rcases KeyLower.lowerInstances_build run with ⟨_,eq_⟩|⟨_,_,_,build_,checked_,cut⟩
  · rw [eq_];exact h
  rw [cut.1]
  exact .rechecked (by rw [KeyLower.ConcreteImage.build_records build_];exact h.products) checked_

theorem Profile.selected {p : Checked} (h : Profile p.records) (run : p.specializeRoots roots mode = .ok (g,named)) : Profile g.records := by
  cases roots
  · cases run; exact h
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,reuse,run⟩ := Result.bind_ok run
  split at run
  · cases run
    rw [(KeyLower.sourceGraph_workers reuse).1]
    exact h
  exact h.lowered run

theorem files (run : Vive.Compiler.fromFiles fs = .ok p) : Profile p.records := by
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,decl,read⟩ := Result.bind_ok run
  exact .checked read (.modules decl)

theorem source (run : Vive.Compiler.fromSource text = .ok p) : Profile p.records := by
  obtain ⟨_,_,run⟩ := Result.bind_ok run
  obtain ⟨_,decl,read⟩ := Result.bind_ok run
  exact .checked read (.modules decl)

/-- After lexical admission and specialization the native layout
    pass succeeds exactly when each required type is representable. -/
theorem selected_layout (read : Vive.Compiler.fromFiles fs = .ok p) (run : p.specializeRoots roots mode = .ok (g,named)) (types) :
    (∃ layout, Layout.make g types = .ok layout) ↔ Layout.Complete g.records types :=
  ((files read).selected run).make_iff types

end ViveProofs.Cost.NativeLayout
