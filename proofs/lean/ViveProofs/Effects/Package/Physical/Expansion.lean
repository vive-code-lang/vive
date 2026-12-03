-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical.Selection
import ViveProofs.Effects.Forward.Authority

/-! A materialized forwarding body calls its immediate physical
    target and uses the first shared grant along the route. -/
namespace ViveProofs.Effects.Package.Physical
open Vive.Surface
open Vive.Surface.Package
open Forwarding

structure Expansion (s : Scope) (contracts : Std.HashMap String FunctionType) (units : Units) (alias : Decl) (t : Token) (table : Resolve.Declarations)
    (key : String) (base output : FunctionDecl) : Prop where
  loaded : declarations units s = .ok table
  selected : (table.get! alias.name.text).decl = alias
  resolves : Forward.Resolves (.shared contracts) table alias.name.text output
  authority : Forward.Authority table alias.name.text key base
  source : Original s units key base
  effects : output.effects = base.effects
  result : ∃ leaf ret, Forward.Below table leaf alias.name.text ∧ Forward.Terminal ret ∧
    Original s units leaf ret ∧ output.result = ret.result
  invokes : Forward.CallsAt output alias.name.toSite t

theorem Batch.expansion (batch : Batch s contracts units ds st out) (mem : Present units p d) (src : d.value = .function fn)
    (call : fn.body = .forwarding t bindings) (selected : (ds.get! d.name.text).decl = d) :
    ∃ key base g, Expansion s contracts units d t ds key base g ∧ g.typeParameters = fn.typeParameters ∧
      Present out p {d with value := .function g} := by
  have edge := request mem ⟨fn,t,bindings,src,call,rfl⟩
  have val : (ds.get! d.name.text).decl.value = .function fn := by rw [selected,src]
  have asked : d.name.text ∈ names units := Array.mem_map.mpr ⟨_,edge,rfl⟩
  obtain ⟨g,resolved,store⟩ := batch.memo.2 _ asked
  have hit := store ⟨fn,t,bindings,val,call⟩
  obtain ⟨_,_,_,invokes⟩ := resolved.immediate val call
  rw [selected] at invokes
  obtain ⟨leaf,_,route,_,decl,final_,ret,_⟩ := resolved.trace
  obtain ⟨name,base,from_,copy⟩ := resolved.authority
  obtain ⟨prev,hdr,params⟩ := resolved.procedure
  have ps := params.trans (congrArg FunctionDecl.typeParameters (DeclValue.function.inj (hdr.symm.trans val)))
  have below : Forward.Below ds leaf d.name.text := by
    rcases route with rfl|path
    · cases DeclValue.function.inj (decl.symm.trans val)
      exact (final_ _ _ call).elim
    · exact path
  have installed := batch.installs mem
  simp only [Resolve.forwardedDecl,hit] at installed
  exact ⟨name,base,g,⟨batch.declarations,selected,resolved,from_,original batch.declarations from_.source.1,copy,
    ⟨leaf,_,below,final_,original batch.declarations decl,ret⟩,invokes⟩,ps,installed⟩

theorem expansion (ok : resolveForwards units s contracts = .ok out) (mem : Present units p d) (distinct : Unshadowed units d)
    (src : d.value = .function fn) (call : fn.body = .forwarding t bindings) :
    ∃ table key base g, Expansion s contracts units d t table key base g ∧ g.typeParameters = fn.typeParameters ∧
      Present out p {d with value := .function g} := by
  have edge := request mem ⟨fn,t,bindings,src,call,rfl⟩
  have some_ : requests units ≠ #[] := by rintro nothing; simp [nothing] at edge
  obtain ⟨ds,_,batch⟩ := (nonempty_iff some_).mp ok
  exact ⟨ds,batch.expansion mem src call (batch.selects mem distinct)⟩

end ViveProofs.Effects.Package.Physical
