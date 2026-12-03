-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Linked.Names
import ViveProofs.CoreSyntax.Linked.CapturedFields

/-! Recover an unchanged schema from its checked declaration in a
    captured, lexically renamed module. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Files Module)
open ViveProofs.Diagnostics
open Captured (Textual parseAt relink)

private theorem untyped (cond : File.direct text) (cache : File.Original prep)
    (read : Vive.Source.parseCore text file imports prep = .ok m) : UntypedFrames m := by
  intro d mem frame
  obtain ⟨_,_,_,site⟩ := File.frame_site cond cache read mem frame
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := site
  rfl

private theorem retained (input : UntypedFrames raw) (used : d ∈ (relink files path raw).declarations.toList)
    (spec : Declared path d f) : d ∈ raw.declarations.toList := by
  unfold relink at used
  cases key : files.names[path]? <;> simp only [key] at used
  · exact used
  · exact member input _ used spec

theorem located (fmt : Textual files path text) (run : files.moduleAt path text = .ok m)
    (found : d ∈ m.declarations.toList) (decl : Declared (m.file.getD "") d f) : Original text (some path) f := by
  have file := (CoreSyntax.Linked.moduleAt_local fmt run).1
  rw [file] at decl
  obtain ⟨unit,read,same⟩ := Captured.moduleAt_linked fmt.toReads run
  obtain ⟨_,_,cache,source⟩ := CoreSyntax.Linked.parseAt_original fmt read
  have cond : File.direct text := (Bool.and_eq_true_iff.mp fmt.format).2
  have old := retained (untyped cond cache source) (same ▸ found) decl
  obtain ⟨_,_,doc,site⟩ := File.frame_site cond cache source old decl.block
  exact ⟨_,_,_,doc,site,decl⟩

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

