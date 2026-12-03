-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Selection

/-! A materialized forwarding body calls its immediate physical
    target and inherits the grant of the terminal declaration. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding

structure Expansion (s : Scope) (units : Units) (alias : Decl) (t : Token) (table : Resolve.Declarations)
    (key : String) (base output : FunctionDecl) : Prop where
  loaded : declarations units s = .ok table
  resolves : Forward.Resolves table alias.name.text output
  route : Forward.Below table key alias.name.text
  terminal : Forward.Terminal base
  source : Original s units key base
  inherits : Forward.Inherits output base
  invokes : Forward.CallsAt output alias.name.toSite t

theorem expansion (ok : resolveForwards units s = .ok out) (mem : Present units p d) (distinct : Unshadowed units d)
    (src : d.value = .function fn) (call : fn.body = .forwarding t bindings) :
    ∃ table key base g, Expansion s units d t table key base g ∧ g.typeParameters = fn.typeParameters ∧
      Present out p {d with value := .function g} := by
  have edge := request mem ⟨fn,t,bindings,src,call,rfl⟩
  have some_ : requests units ≠ #[] := by rintro nothing; simp [nothing] at edge
  obtain ⟨ds,st,batch⟩ := (nonempty_iff some_).mp ok
  have selected := batch.selects mem distinct
  have val : (ds.get! d.name.text).decl.value = .function fn := by rw [selected,src]
  have asked : d.name.text ∈ names units := Array.mem_map.mpr ⟨_,edge,rfl⟩
  obtain ⟨g,resolved,store⟩ := batch.memo.2 _ asked
  have hit := store ⟨fn,t,bindings,val,call⟩
  obtain ⟨_,_,_,invokes⟩ := resolved.immediate val call
  rw [selected] at invokes
  obtain ⟨leaf,base,route,_,decl,final_,copy⟩ := resolved.origin
  obtain ⟨prev,hdr,params⟩ := resolved.procedure
  have ps := params.trans (congrArg FunctionDecl.typeParameters (DeclValue.function.inj (hdr.symm.trans val)))
  have below : Forward.Below ds leaf d.name.text := by
    rcases route with rfl|path
    · cases DeclValue.function.inj (decl.symm.trans val)
      exact (final_ _ _ call).elim
    · exact path
  have installed := batch.installs mem
  simp only [Resolve.forwardedDecl,hit] at installed
  exact ⟨ds,leaf,base,g,⟨batch.declarations,resolved,below,final_,original batch.declarations decl,copy,invokes⟩,ps,installed⟩

end ViveProofs.Effects.Package.Physical
