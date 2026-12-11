-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Activation
import ViveProofs.Renderer.Hosted.Simulation

/-!
# Simulation with a complete invocation as a target step

An ordinary transition is matched one for one. At an accepted
region, the source takes the finite path of its current activation
through its actual return. Cutting the source walk at the end of
this activation leaves a shorter continuation. Conversely each
target region step expands into that unstacked source execution
and restores the saved callers. Prefix reflection also covers
states suspended between complete target steps.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Region (Trace dispatch move)
open Vive.Core.Reference.Machine (stacked)
open Compiler.Correspondence.Region.Reference (withStack walk_stack walk_unstack of_execution)
open Hosted (Matched)
open Provider (Oracle Execution)

structure Model (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) (u : C.TranslationUnit)
    (env : C.Views.Ambient.Services σ) (big : Bool) (P : Machine.Next → C.Views.Program.Next → Prop) : Prop where
  base : Hosted.Simulation p policy oracle (C.Views.Region.move u ⟨some big,true⟩) env.host P
  jump : ∀ {f ks m t st call first}, P (.next f ks m) t → C.Views.Region.dispatch u first t = some call →
    Matched (Complete p policy oracle f m st) (Fast call big env st) (fun a b => P (stacked ks a) b)
  finished : ∀ {r m t first}, P (.stop r m) t → C.Views.Region.dispatch u first t = none

namespace Model
variable {p : Checked} {policy : RunPolicy} {oracle : Oracle σ} {u : C.TranslationUnit}
    {env : C.Views.Ambient.Services σ} {big : Bool} {P : Machine.Next → C.Views.Program.Next → Prop}
    (model : Model p policy oracle u env big P)

abbrev Walk (p : Checked) (policy : RunPolicy) (oracle : Oracle σ) :=
  (Vive.Compiler.Correspondence.Region.Reference.step p policy oracle).Walk

private theorem nonempty (run : Walk p policy oracle n (.next f ks m,st) ev (.stop r mem,last)) : 0 < n := by
  cases run
  omega

include model

private theorem lift (run : Walk p policy oracle n (src,st) events (.stop r mem,last)) (same : P src target) :
    ∃ end_, C.Views.Region.Trace u ⟨some big,true⟩ env first target st end_ last ∧ P (.stop r mem) end_ := by
  induction n using Nat.strongRecOn generalizing src st events first target with
  | ind n ih =>
    cases src with
    | stop stop ms =>
      cases run with
      | nil => exact ⟨target,.refl,same⟩
      | cons dead _ => contradiction
    | next f ks m =>
      cases hit : C.Views.Region.dispatch u first target with
      | none =>
        cases run with
        | @cons _ _ y _ _ _ step_ rest =>
          obtain ⟨y,mid⟩ := y
          obtain ⟨op,taken,pair⟩ := model.base.step same
          obtain ⟨dst,acted,rel⟩ := pair.forward step_.2
          obtain ⟨end_,tail,final⟩ := ih _ (by omega) rest rel
          exact ⟨end_,.next hit taken acted tail,final⟩
      | some call =>
        obtain ⟨i,⟨answer,s⟩,j,ended,local_,tail,count⟩ := walk_unstack (.next f [] m,st) ks run True.intro
        cases answer with
        | next => contradiction
        | stop result mm =>
          have source_ := Vive.Compiler.Correspondence.Region.Reference.execution local_
          have smaller := nonempty local_
          obtain ⟨_,⟨word,ran,rfl⟩,rel⟩ := (model.jump same hit).forward (next := .stop result mm) source_
          obtain ⟨end_,rest,linked⟩ := ih j (by omega) tail rel
          exact ⟨end_,.fast hit ran rest,linked⟩

theorem realizes (source_ : Execution p policy oracle f ks m st out mem last) (same : P (.next f ks m) target) :
    ∃ end_, C.Views.Region.Trace u ⟨some big,true⟩ env first target st end_ last ∧ P (.stop out mem) end_ := by
  obtain ⟨n,w⟩ := of_execution source_
  exact lift model w same

theorem expands (tr : C.Views.Region.Trace u ⟨some big,true⟩ env first target st dst last) (same : P src target) :
    ∃ n s, P s dst ∧ Walk p policy oracle n (src,st) [] (s,last) := by
  induction tr generalizing src with
  | refl => exact ⟨0,src,same,.nil⟩
  | next _ taken ran _ ih =>
    cases src with
    | stop r m => rw [model.base.stop same] at taken; contradiction
    | next f ks m =>
      obtain ⟨op,take_,pair⟩ := model.base.step same
      cases Option.some.inj (taken.symm.trans take_)
      obtain ⟨dst,edge,rel⟩ := pair.reverse ran
      obtain ⟨n,s,end_,rest⟩ := ih rel
      exact ⟨n+1,s,end_,.cons (left := []) ⟨rfl,edge⟩ rest⟩
  | fast hit ran _ ih =>
    cases src with
    | stop => rw [model.finished same] at hit; contradiction
    | next f ks m =>
      obtain ⟨ret,loc,rel⟩ := (model.jump same hit).reverse ⟨_,ran,rfl⟩
      cases ret with
      | next => contradiction
      | stop out mem =>
        obtain ⟨i,sub⟩ := of_execution loc
        have whole := walk_stack (tail := ks) sub
        obtain ⟨j,s,end_,rest⟩ := ih rel
        exact ⟨i+j,s,end_,whole.append rest⟩
end Model

end ViveProofs.Renderer.Views.Region
