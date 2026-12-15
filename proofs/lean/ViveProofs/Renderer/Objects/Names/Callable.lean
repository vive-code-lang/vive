-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Names
import ViveProofs.Packages.Records.Lowering

/-! C names as chosen by the actual callable and package emitters. -/
namespace ViveProofs.Renderer.Objects.Names

open Vive.Core Native

theorem callable (ok : Native.prepareCallable g proc sym nested value policy options workspace binding host = .ok c) :
    c.lowering.layout.namePrefix = scope (if nested || value then some sym else none) ∧
    Native.checkForeignSymbols c.lowering sym = .ok c.providers := by
  have eq : callablePrefix sym nested value = scope (if nested || value then some sym else none) := by
    cases nested <;> cases value <;> rfl
  unfold Native.prepareCallable at ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  cases binding <;> cases host <;> simp only [pure_bind] at ok
  all_goals try contradiction
  all_goals
    obtain ⟨l,ran,ok⟩ := Result.bind_ok ok
    have prefix_ := (Packages.Records.lowered_layout ran (.inl ⟨_,rfl⟩)).2.1.trans eq
    split at ok
    case' isTrue => split at ok <;> try contradiction
  all_goals
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,providers,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    exact ⟨prefix_,providers⟩

theorem distinct (ok : Native.prepareCallable g proc sym nested value policy options workspace binding host = .ok c)
    (x : Declared t) (y : Declared u) (one : t ∈ c.lowering.layout.types) (two : u ∈ c.lowering.layout.types) :
    c.lowering.layout.ctype t = c.lowering.layout.ctype u ↔ t = u := by
  have n : Namespace c.lowering.layout.namePrefix := (callable ok).1 ▸ namespace_ok _
  exact ⟨unique n x y one two,congrArg _⟩

/-- Equal C object names in different embedded callables identify exactly
    the same public concrete type in both selected layouts. -/
theorem callables (ok : Native.prepareCallable g proc sym true value policy options workspace binding host = .ok c)
    (other : Native.prepareCallable g' p' sym' true v' pol' opts' space' b' h' = .ok d)
    (diff : sym ≠ sym') (x : Declared t) (y : Declared u) :
    c.lowering.layout.ctype t = d.lowering.layout.ctype u ↔
      c.lowering.layout.isPublicObject t ∧ d.lowering.layout.isPublicObject u ∧ t = u :=
  across (a := some sym) (b := some sym') (callable ok).1 (callable other).1
    (fun eq => diff (Option.some.inj eq)) x y

/-- Two public by-value entries can share a C unit with disjoint private types. -/
theorem valueRoots (ok : Native.prepareCallable g proc sym false true policy options workspace binding host = .ok c)
    (other : Native.prepareCallable g' p' sym' false true pol' opts' space' b' h' = .ok d)
    (diff : sym ≠ sym') (x : Declared t) (y : Declared u) :
    c.lowering.layout.ctype t = d.lowering.layout.ctype u ↔
      c.lowering.layout.isPublicObject t ∧ d.lowering.layout.isPublicObject u ∧ t = u :=
  across (a := some sym) (b := some sym') (callable ok).1 (callable other).1
    (fun eq => diff (Option.some.inj eq)) x y

theorem recipe {r : Vive.Compiler.Package.Recipe} (ok : r.prepare naming = .ok (g,l)) :
    l.layout.namePrefix = naming ∧ l.layout.separate := by
  obtain ⟨_,ran,eq⟩ := Result.bind_ok ok
  cases eq
  exact (Packages.Records.lowered_layout ran (.inr rfl)).2

theorem recipes {r p : Vive.Compiler.Package.Recipe}
    (ok : r.prepare = .ok (g,l)) (other : p.prepare = .ok (h,z))
    (x : Declared t) (y : Declared u) (same : l.layout.ctype t = z.layout.ctype u) : t = u := by
  obtain ⟨a,b⟩ := recipe ok
  obtain ⟨e,f⟩ := recipe other
  exact shared (.inl a) (a.trans e.symm) x y b f same

end ViveProofs.Renderer.Objects.Names
