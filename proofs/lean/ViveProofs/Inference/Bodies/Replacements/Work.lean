-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Control

/-! The source requirement at a worklist position uses
    every lexical statement and the joint interpretation
    of the shared signatures. It depends only on the
    entering header cells. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Discovery (Language)

def frame (lang : Language) (σ : Assignment) : World :=
  ⟨fun _ => none,fun k => lang.calls.signatures[k]?.map (contract σ),fun _ => false,fun _ => false,0⟩

def requirement (plan : Conversions.Heads) (lang : Language) (w : Work) (σ : Assignment) :=
  ∃ ks ds, Conversions.Groups.Procedure plan.target lang.calls.env none w (frame lang σ) ks ds

def joint (plan : Conversions.Heads) (lang : Language) (work : Array Work) (σ : Assignment) :=
  ∀ w ∈ work, requirement plan lang w σ

theorem frame_stable (h : Discovery.Headers n lang) : Captures n (frame lang) := by
  intro σ τ old
  unfold frame
  congr 1
  funext k
  cases hit : lang.calls.signatures[k]? with
  | none => rfl
  | some f => exact congrArg some (stable_contract (h k f hit) old)

theorem joint_stable (h : Discovery.Headers n lang) : Captures n (joint plan lang work) := by
  intro σ τ old
  unfold joint requirement
  rw [frame_stable h σ τ old]

structure Row (plan : Conversions.Heads) (lang : Language) (w : Work) (xs : Array Stmt) (f : Signature) : Prop where
  function : w.decl.value = .function w.function
  stmt : w.function.body = .statements xs
  lookup : lang.calls.signatures[w.decl.name.text]? = some f
  labels : Group.labels f.params.toList = Group.names w
  block : Block plan xs

def Catalog (plan : Conversions.Heads) (lang : Language) (work : Array Work) :=
  ∀ w ∈ work, ∃ xs f, Row plan lang w xs f

theorem Row.participant (h : Row plan lang w xs f) : Discovery.participant lang w.decl = some (xs,f) := by
  simp [Discovery.participant,h.function,h.stmt,h.lookup]

theorem Row.table (h : Row plan lang w xs f) (σ) :
    (frame lang σ).procedures w.decl.name.text = some (contract σ f) := by simp [frame,h.lookup]

def params (lang : Language) (σ : Assignment) (f : Signature) :=
  Group.Parameters (frame lang σ) (Group.labels f.params.toList) (contract σ f).inputs

def checks (plan : Conversions.Heads) (lang : Language) (σ : Assignment) (w : Work) (f : Signature) (xs : Array Stmt) :=
  ∃ v, params lang σ f v ∧ ∃ z ks ds, Conversions.Scripts.Block plan.target (Group.config lang.calls.env none w (σ f.result)) v xs.toList true z ks ds

theorem Row.requirement (h : Row plan lang w xs f) : Replacements.requirement plan lang w σ ↔ checks plan lang σ w f xs := by
  have start : Group.initial (frame lang σ) = frame lang σ := rfl
  simp only [Replacements.requirement,Conversions.Groups.Procedure,h.table σ,h.stmt,Option.some.injEq,
    FunctionBody.statements.injEq,←h.labels,start]
  constructor
  · rintro ⟨ks,ds,_,_,rfl,rfl,v,p,z,body⟩
    exact ⟨v,p,z,ks,ds,body⟩
  · rintro ⟨v,p,z,ks,ds,body⟩
    exact ⟨ks,ds,_,_,rfl,rfl,v,p,z,body⟩

end ViveProofs.Inference.Bodies.Replacements
