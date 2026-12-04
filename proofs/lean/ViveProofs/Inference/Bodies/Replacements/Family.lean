-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Iteration
import ViveProofs.Inference.Bodies.Checking.Initial

/-! The private worklist and the lexical reader share
    the same set of raw worlds. Requirements and
    suggestions in a raw world are collected before
    the final defaulting decision. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open Conversions (Heads)
open PrivateInputs (context)
open Headers (Schema specification preparedLanguage)
open Setup (Declared Environments position)

structure Covers (plan : Heads) (work : Array Work) (q : Problem) : Prop where
  input : Input plan (PrivateInputs.context q)
  catalog : Catalog plan (preparedLanguage q) work

def BodiesOf (plan : Heads) (s : Schema) (ws : Array Work) (w : World) :=
  ∀ a ∈ ws, ∃ hs ds, Conversions.Groups.Procedure plan.target s.env none a w hs ds

def Family (plan : Heads) (s : Schema) (ws : Array Work) (w : World) := Environments s (Declared s) w ∧ BodiesOf plan s ws w

def Needs (plan : Heads) (s : Schema) (ws : Array Work) (a : Headers.Address) (t : Ty) :=
  ∀ w, Family plan s ws w → position a w = some t

variable {plan : Heads} {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker)
include prep

theorem input_from (choose : ∀ n, plan.allowed n → Selected (preparedLanguage checker.problem) plan n) :
    Input plan (PrivateInputs.context checker.problem) := by
  have cat := (Headers.prepared prep).catalog
  exact ⟨cat.frame.valid.bounded,cat.headers,by simp [PrivateInputs.context,Discovery.Locals],
    by simp [BoundedEdges,edges,PrivateInputs.context,Discovery.Replacement.Scoped],choose⟩

theorem catalog_from (distinct : Setup.Distinct work) (shapes : Persistence.Shapes work.toList)
    (bodies : ∀ w ∈ work, ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms plan.allowed env xs) :
    Catalog plan (preparedLanguage checker.problem) work := by
  intro w hit
  obtain ⟨xs,where_,forms⟩ := bodies w hit
  obtain ⟨f,sig,layout⟩ := Headers.prepared_row prep distinct.unique hit
  exact ⟨xs,f,shapes _ (Array.mem_toList.mpr hit),where_,sig,Setup.labels layout,script forms⟩

theorem scope (rep : Headers.Realizes checker.problem σ ρ) :
    frame (preparedLanguage checker.problem) σ = Declarations.table (specification work env ts) ρ := by
  change Group.initial (world checker.problem σ) = Setup.incoming (Headers.planned work env) ρ
  rw [Setup.initial rep,(Headers.prepared prep).rows]

theorem source : joint plan (preparedLanguage checker.problem) work σ ↔
    BodiesOf plan (specification work env ts) work (frame (preparedLanguage checker.problem) σ) := by
  have e : (preparedLanguage checker.problem).calls.env = env := (Headers.prepared prep).env
  unfold joint requirement BodiesOf
  rw [e]; rfl

theorem family : Family plan (specification work env ts) work w ↔
    ∃ σ, Solves plan (PrivateInputs.context checker.problem) work σ ∧ frame (preparedLanguage checker.problem) σ = w := by
  have info := Headers.prepared prep
  constructor
  · rintro ⟨⟨ρ,ext_,rfl⟩,bodies⟩
    obtain ⟨σ,m,rep⟩ := info.catalog.realize (ρ := ρ) (by rw [info.rows]; exact ext_)
    have eq := scope prep rep
    refine ⟨σ,⟨m,(source prep).mpr ?_⟩,eq⟩
    rw [eq]; exact bodies
  · rintro ⟨σ,⟨m,ys⟩,rfl⟩
    have rep := Headers.projection checker.problem σ
    have fam := rep.respects info.catalog.frame m
    rw [info.rows] at fam
    exact ⟨⟨_,fam,(scope prep rep).symm⟩,(source prep).mp ys⟩

theorem needed (found : Headers.reference checker.problem a = some i) :
    Required plan (PrivateInputs.context checker.problem) work i t ↔ Needs plan (specification work env ts) work a t := by
  have pos (σ) : position a (frame (preparedLanguage checker.problem) σ) = some (σ i) := by
    change position a (world checker.problem σ) = _
    simp [Setup.position_map,found]
  constructor
  · intro req w h
    obtain ⟨σ,model,rfl⟩ := (family prep).mp h
    rw [pos,req σ model]
  · intro req σ model
    exact Option.some.inj ((pos σ).symm.trans (req _ ((family prep).mpr ⟨σ,model,rfl⟩)))

end ViveProofs.Inference.Bodies.Replacements
