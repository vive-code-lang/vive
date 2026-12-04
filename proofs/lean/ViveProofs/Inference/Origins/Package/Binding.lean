-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Resolve
import ViveProofs.Effects.Package.Claims.Forms
import ViveProofs.Inference.Package.Implementation.Labels

/-! Package linking preserves lexical bindings in ordinary declarations and the locally authored formal names of shared implementations. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open ViveProofs.Effects.Package.Implementation (shared_iff)
open ViveProofs.Effects.Package.Claims (original_function)
open Inference.Package.Implementation (rename_parameters)

/-- Lexical occurrence in an implementation clause. Its local parameter
    names come from the body file, including names that differ from the
    corresponding shared interface labels. -/
def Implements (params : Array Token) (body : Array Stmt) (k : Key) (t : Token) :=
  (t ∈ params ∧ t.toSite.key = k) ∨ Block params.toList.reverse body.toList k t

def Binds (d : Decl) (k : Key) (t : Token) :=
  Edge d k t ∨ ∃ params body, d.value = .implements params body ∧ Implements params body k t

private theorem selected (ok : linkDeclaration ctx d = .ok out) (value : d.value = .function f) :
    ∃ g, Adjusted f g ∧ linkFunction ctx d g = .ok out := by
  simp only [linkDeclaration,value] at ok
  cases h : ctx.owner.members[d.name.text]? <;> simp only [h,pure_bind] at ok
  · exact ⟨f,⟨rfl,fun _ h => h⟩,ok⟩
  split at ok
  · exact ⟨f,⟨rfl,fun _ h => h⟩,ok⟩
  obtain ⟨g,src,got⟩ := bind_ok ok
  refine ⟨g,?_,got⟩
  rw [(shared_iff.mp src).2]
  exact ⟨rfl,fun _ h => h⟩

theorem function_edge (ok : linkDeclaration ctx d = .ok out) (value : d.value = .function f) (hit : Edge out k t) :
    d.name.toSite = out.name.toSite ∧ Edge d k t := by
  obtain ⟨_,adj,run⟩ := selected ok value
  obtain ⟨site,rel⟩ := link run hit
  exact ⟨site,hit.1,by rw [site];exact hit.2.1,f,value,adj.source rel⟩

private theorem joined (ok : linkDeclaration ctx d = .ok out) (val : d.value = .implements ns xs) :
    ∃ f, written f = ns.toList ∧ f.body = .statements xs ∧ linkFunction ctx d f = .ok out := by
  simp only [linkDeclaration,val] at ok
  split at ok <;> try contradiction
  rename_i ent eq
  split at ok <;> try contradiction
  rename_i same
  simp only [pure_bind] at ok
  obtain ⟨ps,got,ok⟩ := bind_ok ok
  have arity : ent.params.size = ns.size := by simp at same;exact same.symm
  have names_ := (rename_parameters arity got).names
  refine ⟨_,?_,rfl,ok⟩
  change ps.toList.map ParamDecl.name = _
  rw [←Array.toList_map,names_]

theorem implementation (ok : linkDeclaration ctx d = .ok out) (value : d.value = .implements ns xs) (hit : Edge out k t) :
    d.name.toSite = out.name.toSite ∧ Implements ns xs k t := by
  obtain ⟨_,names_,body,run⟩ := joined ok value
  obtain ⟨site,rel⟩ := link run hit
  rw [names_] at rel
  refine ⟨site,?_⟩
  cases rel with
  | parameter mem => exact .inl ⟨Array.mem_toList.mp mem,rfl⟩
  | body eq edge => cases FunctionBody.statements.inj (body.symm.trans eq); exact .inr edge

theorem original (ok : linkDeclaration ctx d = .ok out) (hit : Edge out k t) : d.name.toSite = out.name.toSite ∧ Binds d k t := by
  obtain ⟨_,val,_⟩ := hit.2.2
  rcases original_function ok ⟨_,val⟩ with ⟨_,source⟩|⟨_,_,impl⟩
  · obtain ⟨site,edge⟩ := function_edge ok source hit
    exact ⟨site,.inl edge⟩
  · obtain ⟨site,edge⟩ := implementation ok impl hit
    exact ⟨site,.inr ⟨_,_,impl,edge⟩⟩

end Package

end ViveProofs.Inference.Origins
