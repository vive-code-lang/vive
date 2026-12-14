-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Linked.Names
import ViveProofs.CoreSyntax.Linked.CapturedFields

/-! Recover an unchanged schema from its checked declaration in a
    captured, lexically renamed module. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Files Module)
open ViveProofs.Diagnostics
open Captured (Textual Relinked)

private theorem retained (scope : Relinked files path raw unit) (used : d ∈ unit.declarations.toList)
    (spec : Declared path d f) : ∃ old ∈ raw.declarations.toList, ∃ key, Declared path old {f with key} := by
  obtain ⟨out,run,rfl⟩ := scope
  cases key : files.names[path]? <;> rw [key] at run
  · cases Except.ok.inj run
    exact ⟨d,used,f.key,spec⟩
  · exact member run used spec

theorem located (fmt : Textual files path text) (run : files.moduleAt path text = .ok m)
    (found : d ∈ m.declarations.toList) (decl : Declared (m.file.getD "") d f) : Original text (some path) f := by
  have file := (CoreSyntax.Linked.moduleAt_local fmt run).1
  rw [file] at decl
  obtain ⟨unit,read,same⟩ := Captured.moduleAt_linked run
  obtain ⟨_,_,cache,source⟩ := CoreSyntax.Linked.parseAt_original fmt read
  have cond : File.direct text := fmt.format
  obtain ⟨_,old,_,layout⟩ := retained same found decl
  obtain ⟨_,_,doc,site⟩ := File.frame_site cond cache source old layout.block
  have authored := in_source site layout
  exact ⟨_,_,_,doc,site,authored⟩

theorem included (read : Surface.OrderedModules files ms) (mem : m ∈ ms) :
    ∃ p t, (p,t) ∈ files.texts ∧ files.moduleAt p t = .ok m := by
  have here := List.mem_map_of_mem (f := fun m => (Except.ok m : Except String Module)) mem
  rw [←read] at here
  obtain ⟨⟨p,t⟩,has,where_⟩ := List.mem_map.mp here
  exact ⟨p,t,has,where_⟩

theorem provider (files_ : Textual.all files) (read : Surface.OrderedModules files ms) (src : Origin ms f) :
    ∃ text, (f.origin,text) ∈ files.texts ∧ Original text (some f.origin) f := by
  obtain ⟨m,mem,d,has,decl⟩ := src
  obtain ⟨path,text,here,run⟩ := included read mem
  have fmt := files_ _ _ here
  have owner := (CoreSyntax.Linked.moduleAt_local fmt run).1
  have used := located fmt run has decl
  rw [decl.origin,owner]
  exact ⟨text,here,used⟩

end ViveProofs.CoreSyntax.Schemas.Linked

