-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Flow
import ViveProofs.Inference.Bodies.Records.Script

/-! Between procedures the formal types remain
    determined even as the lexical environment is
    reset for the next body. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Group (ReadyGroup initial initial_scope shared)
open Blocks (Config)

def Table (q : Problem) := UniformOn q (fun σ => (world q σ).procedures)

theorem Uniform.table (h : Uniform q) : Table q :=
  fun _ _ m n => congrArg World.procedures (h _ _ m n)

theorem Table.after (t : Table q) (move : Change q z cs phase) : Table z := by
  intro σ τ left right
  simp only [shared move.same]
  exact t _ _ (move.preserves σ left) (move.preserves τ right)

structure Incoming (env : TypeEnv) (allowed : Token → Prop) (q : Problem) : Prop where
  matches_ : q.env = env
  layout : Layout env
  ready : ReadyGroup (Procedure env allowed) q
  table : Table q

theorem Incoming.after (h : Incoming env allowed q) (move : Change q z cs .group) : Incoming env allowed z :=
  ⟨move.same.env.trans h.matches_,h.layout,h.ready.after move,h.table.after move⟩

theorem Incoming.enters {w : Work} (h : Incoming env allowed q) (ret : Ordinary q.env ty) : Entry env allowed (w.start ty q) := by
  have start := h.ready.begin_ (w := w) ret
  refine ⟨⟨h.matches_,h.layout,start.context,?_⟩,start.result,start.settled⟩
  intro σ τ left right
  have eq : (world q σ).procedures = (world q τ).procedures := h.table σ τ left right
  simp only [initial_scope]
  unfold initial
  rw [eq]

theorem Uniform.slots {name : String} {f : Signature} (h : Uniform q) (hit : q.signatures[name]? = some f) : UniformOn q (slots q f.params.toList) := by
  intro σ τ m n
  have eq := h σ τ m n
  have val := congrArg (fun w => w.procedures name) eq
  simp only [world,hit,Option.map_some,Option.some.injEq] at val
  have both : contract σ f = contract τ f := Option.some.inj val
  have v := congrArg Bodies.Contract.inputs both
  exact Prod.ext eq v

def Authored (env : TypeEnv) (binder : Option Ty) (w : Work) (table : World) (ds : List Demand) :=
  ∃ f xs, table.procedures w.decl.name.text = some f ∧ w.function.body = .statements xs ∧
    ∃ locals, Group.Parameters (initial table) (Group.names w) f.inputs locals ∧
      ∃ out, block ⟨w.path,env,binder,f.result⟩ xs.toList locals (true,out) ds

def law (env : TypeEnv) (binder : Option Ty) (w : Work) : Rule World Unit := fun g _ => Authored env binder w g

theorem same_authored (h : Same q z phase) :
    Authored z.env z.binder? w (world z σ) = Authored q.env q.binder? w (world q σ) := by
  unfold Authored
  rw [Group.initial_shared h,Group.shared h,h.env,h.binder]

def Syntax (env : TypeEnv) (allowed : Token → Prop) (w : Work) :=
  ∃ xs, w.function.body = .statements xs ∧ Forms allowed env xs

structure Supported (env : TypeEnv) (allowed : Token → Prop) (q : Problem) (w : Work) : Prop where
  header : ∃ sig t, Group.Header q w sig t
  syntax_ : Syntax env allowed w

theorem Supported.after (h : Supported env allowed q w) (move : Change q z cs phase) : Supported env allowed z w := by
  obtain ⟨sig,t,k⟩ := h.header
  exact ⟨⟨sig,t,k.after move⟩,h.syntax_⟩

end ViveProofs.Inference.Bodies.Records
