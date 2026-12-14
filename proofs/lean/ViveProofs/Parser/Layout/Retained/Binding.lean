-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Sources.Frames
import ViveProofs.Parser.Layout.Rendering
import ViveProofs.Text.Prefix

/-! Binding layouts changes the signatures of group-bearing frames.
    The lexical body, declaration and environment for local names
    remain associated with the authored header. -/
namespace ViveProofs.Parser.Layout.Retained
open Vive.Compiler.Correspondence
open Vive.Core.Result (bind_ok)

def Flat (sig : Vive.Source.Signature) :=
  (sig.entry.any (· matches .group _) || (sig.ok.fields ++ sig.err.fields).any (·.startsWith "%")) = false

structure Bound (a b : Frame.Source) : Prop where
  body : b.body = a.body
  decl : b.declaration = a.declaration
  enclosing : b.enclosing = a.enclosing
  resolve : b.resolve = a.resolve
  expansion : b.expansion = a.expansion
  params : b.params = a.params
  environment : b.environment = a.environment
  defaults : b.defaults = a.defaults
  types : b.types = a.types
  imports : b.imports = a.imports
  slice : b.slice? = a.slice?
  signature : Flat a.signature → b.signature = a.signature

theorem bound (h : bindLayouts schemas file worker source = .ok parent) : Bound source parent := by
  unfold bindLayouts at h
  obtain ⟨ls,_,h⟩ := bind_ok h
  dsimp only at h
  split at h
  · rename_i hasGroups
    obtain ⟨_,_,h⟩ := bind_ok h
    obtain ⟨decl,_,h⟩ := bind_ok h
    split at h
    · cases h
      refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      intro flat
      simp only [Vive.Frontend.Layouts.grouped,Vive.Source.Signature.hasGroups,Text.isPrefixOf_eq,←List.any_append] at hasGroups
      cases hasGroups.symm.trans flat
    · cases h
  · cases h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem definition_bound {source : Frame.Source} (first : source.enclosing = none) (plain : source.slice? = none)
    (built : LogicalSource.definition doc source = .ok d)
    (linked : d.link doc target resolve = .ok o) : Bound {source with resolve} o.base.owner := by
  unfold LogicalSource.definition at built
  split at built
  · cases built
    unfold LogicalSource.Definition.link at linked
    obtain ⟨base,made,linked⟩ := bind_ok linked
    cases linked
    have k := bound made
    exact ⟨k.body,k.decl,first.symm,k.resolve,k.expansion,k.params,k.environment,
      k.defaults,k.types,k.imports,plain.symm,k.signature⟩
  · obtain ⟨_,_,built⟩ := bind_ok built
    obtain ⟨base,made,built⟩ := bind_ok built
    obtain ⟨_,_,built⟩ := bind_ok built
    cases built
    cases linked
    have k := bound made
    exact ⟨k.body,k.decl,first.symm,rfl,k.expansion,k.params,k.environment,
      k.defaults,k.types,k.imports,plain.symm,k.signature⟩

end ViveProofs.Parser.Layout.Retained
