-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Claims.Retention

/-! A shared implementation can also be an alias. Its declared
    bound and local limit survive a materialized forwarding call.
    The unique implementation claim identifies the selected alias. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Physical (Batch Present)
open Generation (InBody InBlock)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Manifest.Observation M}

inductive Rendered (scope : Scope) (units : Forwarding.Units) (d : Decl) : Decl → Prop where
  | same : Rendered scope units d d
  | call (src : d.value = .function f) (body : f.body = .forwarding t bindings)
      (expansion : Physical.Expansion scope contracts units d t ds name base fn) :
      Rendered scope units d {d with value := .function fn}

theorem Rendered.same_of_plain (r : Rendered s units d out) (value : d.value = .function f) (plain : Physical.Plain f.body) :
    d = out := by
  cases r with
  | same => rfl
  | call src body _ => cases DeclValue.function.inj (value.symm.trans src); exact (plain _ _ body).elim

private theorem scope (call : Forward.CallsAt fn site t) : ¬InBody fn.body := by
  obtain ⟨_,val⟩ := call
  simp only [val,InBody,InBlock]
  rintro ⟨s,mem,sub⟩
  simp at mem
  subst s
  rw [Generation.scope_iff] at sub
  simp [Generation.subblocks] at sub

theorem Rendered.bounds (r : Rendered s units d out) (value : d.value = .function f) :
    ∃ g, out.value = .function g ∧ g.typeParameters = f.typeParameters ∧ g.implementationEffects = f.implementationEffects ∧
      (f.effects.isSome → g.effects = f.effects) ∧ (InBody g.body ↔ InBody f.body) := by
  cases r with
  | same => exact ⟨f,value,rfl,rfl,fun _ => rfl,Iff.rfl⟩
  | @call _ target bs _ ds _ _ fn src body step =>
    cases DeclValue.function.inj (value.symm.trans src)
    have raw : (ds.get! d.name.text).decl.value = .function f := by rw [step.selected,value]
    obtain ⟨params,lim⟩ := step.resolves.implementation raw
    exact ⟨fn,rfl,params,lim,fun present => step.resolves.supplies (.supplied raw present),
      iff_of_false (scope step.invokes) (by simp [InBody,body])⟩

private theorem selected (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) (src : Issued i t.imported.env deps c r)
    (loc : Present t.sources.sources c.file.disk r) (batch : Physical.Batch i.scope t.imported.env.signatures t.inputs ds st out)
    (alias_ : Forward.Alias ds r.name.text) : (ds.get! r.name.text).decl = r := by
  obtain ⟨f,target,bs,found,route⟩ := alias_
  rcases Physical.original batch.declarations found with ⟨a,hit,form⟩|⟨_,_,_,_,done_,_⟩
  · obtain ⟨mem,eq⟩ := Physical.local_source hit
    obtain ⟨file,u,in_,d,here,rfl⟩ := Physical.entries_iff.mp mem
    rw [Physical.get! (Physical.local_kept batch.declarations hit)]
    exact (same_alias cap run impl src loc ⟨u,in_,here⟩ ⟨f,target,bs,form,route,rfl⟩ eq).1
  · cases done_.symm.trans route

theorem render (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) (src : Issued i t.imported.env deps c r)
    (loc : Present t.sources.sources c.file.disk r) (fw : resolveForwards t.inputs i.scope t.imported.env.signatures = .ok out) :
    ∃ d, Present out c.file.disk d ∧ Rendered i.scope t.inputs r d := by
  have local_ := Preparation.entering loc
  by_cases quiet : Forwarding.requests t.inputs = #[]
  · rw [Physical.empty quiet] at fw
    cases fw
    exact ⟨r,local_,.same⟩
  obtain ⟨ds,st,batch⟩ := (Physical.nonempty_iff quiet).mp fw
  by_cases hit : r.name.text ∈ st.resolved
  · have call := batch.memoized_iff.mp hit
    have chosen := selected cap run impl src loc batch call
    obtain ⟨f,target,bs,found,route⟩ := call
    rw [chosen] at found
    obtain ⟨_,_,_,made,_,sent⟩ := batch.expansion local_ found route chosen
    exact ⟨_,sent,.call found route made⟩
  · have installed := batch.installs local_
    rw [Resolve.forwardedDecl,Std.HashMap.getElem?_eq_none hit] at installed
    exact ⟨r,installed,.same⟩

theorem rendered (cap : Manifest.Captured o pkg ordinary specs docs trace i)
    (run : Preparation.Run i provider retain deps t result) (impl : Implements i c) :
    ∃ units p d out, Preparation.Active i.scope t.sources.sources t.imported provider t.required.names units p ∧
      t.checked.pipeline = some p ∧ Issued i t.imported.env deps c d ∧ Rendered i.scope t.inputs d out ∧
      Present units c.file.disk out := by
  obtain ⟨r,loc,src⟩ := issued run.localUnits impl
  have some_ : t.sources.sources ≠ #[] := by rintro empty; simp [Present,empty] at loc
  obtain ⟨units,p,active,check,_⟩ := run.active some_
  obtain ⟨d,here,done_⟩ := render cap run impl src loc active.forwards
  exact ⟨units,p,r,d,active,check,src,done_,here⟩

end ViveProofs.Effects.Package.Claims
