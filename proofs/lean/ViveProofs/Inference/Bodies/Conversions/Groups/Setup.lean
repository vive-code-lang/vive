-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Groups.Position
import ViveProofs.Inference.Bodies.Conversions.Groups.Solve
import ViveProofs.Inference.Bodies.Setup.Source
import ViveProofs.Inference.Bodies.Checking.Policy

/-! The source context is specified by its written
    plans and the positions known at entry. It selects
    a procedure or a numeric target for each call. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Setup (Answer Known Installation Available Environments Distinct OrdinaryAnswers)
open Checking (Policies)

def destinations (s : Schema) := targets s.env none

def allowedBy (s : Schema) (answer : Answer) (n : Token) :=
  match destinations s n with
  | none => Available s answer n
  | some t => Calls.Named s.language.calls n (.conversion t) ∧ Ordinary s.env t

def scopeOf (s : Schema) (answer : Answer) : Heads := ⟨allowedBy s answer,destinations s⟩

def coding (s : Schema) := Procedure (destinations s) s.env none

def script (s : Schema) (ws : Array Work) := language (coding s) ws.toList

def valid (s : Schema) (ws : Array Work) (answer : Answer) := Admissible (Environments s answer) (script s ws) s.env

def before (s : Schema) (ws : Array Work) (answer : Answer) := Required (Raw (Environments s answer) (script s ws))

def after (s : Schema) (ws : Array Work) (answer : Answer) := Required (Typed (Environments s answer) (script s ws))

def Forms (s : Schema) (answer : Answer) (ws : Array Work) :=
  ∀ w ∈ ws, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms (allowedBy s answer) s.env xs

structure Source (s : Schema) (ws : Array Work) (answer : Answer) : Prop where
  distinct : Distinct ws
  ordinary : OrdinaryAnswers s.env answer
  bodies : Forms s answer ws

variable {ws : Array Work} {ts : Headers.Templates} {env : TypeEnv} {answer : Answer}
variable (prep : prepare ws env ext ts = .ok checker) (ins : Installation checker.problem q)
include prep ins

theorem effective_eq : effective (destinations (specification ws env ts)) q = coding (specification ws env ts) := by
  unfold effective coding
  rw [Setup.environment prep ins,(Setup.fresh prep ins).noBinder]
  rfl

variable (sel : Known q = answer) (p : Source (specification ws env ts) ws answer)
include sel p

theorem start : Entry (scopeOf (specification ws env ts) answer) q := by
  let s := specification ws env ts
  have ready := Setup.ready prep ins p.distinct sel p.ordinary
  refine ⟨⟨⟨ready,Setup.allocated prep ins,?_⟩,?_⟩,Setup.settled prep ins⟩
  · intro n ⟨use,hit⟩
    apply Setup.callable prep ins sel
    change destinations (specification ws env ts) n = none at hit
    simpa [scopeOf,allowedBy,hit] using use
  · intro n t use hit
    change destinations s n = some t at hit
    change allowedBy s answer n at use
    rw [allowedBy,hit] at use
    unfold Selectable
    simp only [Calls.Named,Calls.Scope.numeric,scope,Setup.environment prep ins,(Setup.fresh prep ins).noBinder]
    exact use

omit sel in
theorem shapes : Checking.Shapes (allowedBy (specification ws env ts) answer) q ws.toList := by
  intro w mem
  have hit := Array.mem_toList.mp mem
  obtain ⟨f,found,layout⟩ := Headers.prepared_row prep p.distinct.unique hit
  refine ⟨⟨f,ins.signatures.symm ▸ found,Setup.labels layout⟩,?_⟩
  rw [Setup.environment prep ins]
  exact p.bodies w hit

theorem built (policies : Policies env ws answer) : Builds q (coding (specification ws env ts)) ws := by
  have e := start prep ins sel p
  rw [←effective_eq prep ins]
  refine generates (lang := scopeOf (specification ws env ts) answer) ⟨e,fun w m => ?_⟩
  obtain ⟨t,h⟩ := policies w m
  obtain ⟨f,k⟩ := Setup.active prep ins sel p.distinct.unique m h
  exact ⟨⟨f,t,k⟩,((shapes prep ins p) w (Array.mem_toList.mpr m)).body⟩

theorem assessed (run : ws.mapM infer q = .ok rows z) :
    Builds q (coding (specification ws env ts)) ws ∧ Checking.HeadersAt z ws.toList := by
  have h := generated (start prep ins sel p) (shapes prep ins p) run
  change Builds q (effective (destinations (specification ws env ts)) q) ws ∧ _ at h
  rwa [effective_eq prep ins] at h

end ViveProofs.Inference.Bodies.Conversions.Groups
