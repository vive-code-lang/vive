-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Body
import ViveProofs.Inference.Bodies.Group.Solve

/-! Every monomorphic procedure in the group has the
    same signature table. The lexical scope of each
    starts with its declared parameter names. -/
namespace ViveProofs.Inference.Bodies.Conversions.Groups
open Vive.Surface Vive.Surface.Elaboration Unification

open Group (initial names Header config)
open Blocks (Forms)

abbrev Law := Work → World → Hints → List Demand → Prop

def Procedure (dest : Targets) (env : TypeEnv) (binder : Option Ty) : Law :=
  fun w table hs ds => ∃ f xs, table.procedures w.decl.name.text = some f ∧ w.function.body = .statements xs ∧
    ∃ locals, Group.Parameters (initial table) (names w) f.inputs locals ∧
      ∃ out, Scripts.Block dest (config env binder w f.result) locals xs.toList true out hs ds

def effective (dest : Targets) (q : Problem) : Law := Procedure dest q.env q.binder?

def ruleOf (law : Law) (w : Work) : Policy World Unit := fun table out => law w table out.2

inductive Joint (rule : Law) (table : World) : List Work → Hints → List Demand → Prop
  | nil : Joint rule table [] [] []
  | cons (entry : rule w table hs ds) (more : Joint rule table ws ks us) :
    Joint rule table (w::ws) (hs ++ ks) (ds ++ us)

theorem empty : Joint rule table [] hs ds ↔ ds = [] ∧ hs = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; constructor

theorem cons : Joint rule table (w::ws) hs ds ↔
    ∃ l r ps qs, rule w table l ps ∧ Joint rule table ws r qs ∧ hs = l ++ r ∧ ds = ps ++ qs := by
  constructor
  · intro h; cases h; exact ⟨_,_,_,_,by assumption,by assumption,rfl,rfl⟩
  · rintro ⟨_,_,_,_,h,k,rfl,rfl⟩; exact .cons h k

def language (rule : Law) (ws : List Work) : Policy World Unit := fun table out => Joint rule table ws out.2

theorem same (h : Moves q z cs phase) :
    effective dest z w (world z σ) = effective dest q w (world q σ) := by
  have b : z.binder? = q.binder? := h.same.binder
  have eq : initial (world z σ) = initial (world q σ) := Group.initial_shared (q := erase q) (z := erase z) h.same
  have key : (world z σ).procedures = (world q σ).procedures := Group.shared (q := erase q) (z := erase z) h.same
  funext hs ds
  unfold effective Procedure
  rw [h.env,b,eq,key]

theorem same_joint (h : Moves q z cs phase) (ws : List Work) :
    Joint (effective dest z) (world z σ) ws = Joint (effective dest q) (world q σ) ws := by
  induction ws with
  | nil => funext hs ds; simp [empty]
  | cons a ws ih => funext hs ds; simp only [cons,same h,ih]

structure Entry (lang : Heads) (q : Problem) : Prop where
  inputs : Input lang q
  empty : q.pending.isEmpty

theorem Entry.plain (h : Entry lang q) : Group.ReadyGroup lang.procedure q := ⟨h.inputs.base,h.empty⟩

theorem Entry.after (h : Entry lang q) (k : Moves q z cs phase) : Entry lang z :=
  ⟨h.inputs.after k,k.same.settled.symm ▸ h.empty⟩

theorem Entry.start {w : Work} (h : Entry lang q) (r : Ordinary q.env ret) : Scripts.Entry lang (w.start ret q) :=
  ⟨h.inputs.after (erased (Group.start h.inputs.ready)),r,h.empty⟩

end ViveProofs.Inference.Bodies.Conversions.Groups
