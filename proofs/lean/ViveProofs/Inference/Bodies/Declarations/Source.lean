-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Block

/-! A resolved source procedure has the position plan determined
    by its header. The shared grammar describes which heads
    private discovery and body inference both select. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema Family specification)
open Setup (incoming)

def SharedBody (s : Schema) (w : Work) := ∀ xs, w.function.body = .statements xs → Script (Head s) xs.toList

def SharedBodies (s : Schema) (work : Array Work) := ∀ w ∈ work, SharedBody s w

structure Placed (s : Schema) (w : Work) : Prop where
  decl : w.decl.value = .function w.function
  plan : s.plans w.decl.name.text = some (Headers.source s.env w)
  shared : SharedBody s w

def Program (s : Schema) (work : Array Work) := ∀ w ∈ work, Placed s w

theorem placed (unique : Headers.UniqueNames work) (shape : Persistence.Shapes work.toList)
    (heads : SharedBodies (specification work env ts) work) : Program (specification work env ts) work := by
  intro w hit
  refine ⟨shape w (Array.mem_toList.mpr hit),?_,heads w hit⟩
  simp [specification,Headers.planned,Headers.authored_name unique hit]

theorem from_units (unique : Headers.UniqueNames (workList units))
    (heads : SharedBodies (specification (workList units) env ts) (workList units)) :
    Program (specification (workList units) env ts) (workList units) :=
  placed unique (fun _ h => ((Effects.Generation.work_iff ..).mp (Array.mem_toList.mp h)).function) heads

def own (s : Schema) (w : Work) (ρ : Family) := Headers.ground ρ w.decl.name.text (Headers.source s.env w)
def table (s : Schema) (ρ : Family) := incoming s.plans ρ

theorem Placed.local_ (h : Placed s w) (ρ) : Headers.assignment s.plans ρ w.decl.name.text = some (own s w ρ) := by
  simp [Headers.assignment,h.plan,own]

theorem Placed.contract (h : Placed s w) (ρ) :
    (table s ρ).procedures w.decl.name.text = some (Setup.ofGround (own s w ρ)) := by simp [table,incoming,h.local_ ρ]

theorem Placed.code (h : Placed s w) (body : w.function.body = .statements xs) : Headers.code w.decl = some xs := by
  simp [Headers.code,h.decl,body]

theorem labels (s : Schema) (w : Work) (ρ : Family) : (own s w ρ).params.map Prod.fst = Group.names w :=
  names w s.env ρ

theorem arity (s : Schema) (w : Work) (ρ : Family) : (Group.names w).length = (Headers.types (own s w ρ)).length := by
  simp [←labels s w ρ,Headers.types]

def Procedure (s : Schema) (w : Work) (ρ : Family) := Group.Procedure s.env none w (table s ρ)

def Joint (s : Schema) (work : Array Work) (ρ : Family) :=
  Headers.Respects s.plans ρ ∧ ∀ w ∈ work, ∃ ds, Procedure s w ρ ds

def Placement (s : Schema) (w : Work) (ρ : Family) (locals : World) :=
  Group.Parameters (Group.initial (table s ρ)) (Group.names w) (Headers.types (own s w ρ)) locals

theorem Placement.from_header (h : Placement s w ρ locals) :
    locals.locals = Headers.lexical (own s w ρ) ∧ locals.procedures = (table s ρ).procedures := by
  unfold Placement at h
  rw [←labels s w ρ] at h
  exact initial h

theorem Placement.rebind (h : Placement s w ρ locals) (family : Family) :
    ∃ v, Placement s w family v ∧ SameKeys locals v :=
  relocate h (SameKeys.initial ..) (arity s w family)

def ReadsBody (s : Schema) (w : Work) (ρ : Family) (xs : Array Stmt) (ds : List Demand) :=
  ∃ v, Placement s w ρ v ∧ ∃ z, Blocks.Block (Group.config s.env none w (own s w ρ).result) v xs.toList true z ds

theorem Placed.procedure (h : Placed s w) : Procedure s w ρ ds ↔
    ∃ xs, w.function.body = .statements xs ∧ ReadsBody s w ρ xs ds := by
  simp only [Procedure,Group.Procedure,h.contract ρ,Option.some.injEq]
  simp [ReadsBody,Placement,Setup.ofGround]

end ViveProofs.Inference.Bodies.Declarations
