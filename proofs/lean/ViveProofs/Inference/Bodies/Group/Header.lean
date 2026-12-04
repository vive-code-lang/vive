-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Entry
import ViveProofs.Inference.Bodies.Group.Formals
import ViveProofs.Inference.Bodies.Blocks.Body

/-! The environment for a procedure begins with its own lexical
    scope and the shared procedure table. Its declared result
    is already fixed before its body is read. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

def names (w : Work) := w.function.params.toList.map (fun p => p.name.text)

structure Header (q : Problem) (w : Work) (sig : Signature) (ret : Ty) : Prop where
  lookup : q.signatures[w.decl.name.text]? = some sig
  names : labels sig.params.toList = Group.names w
  entry : Persistence.Entry w sig (Persistence.facts q) ret

theorem Header.after (h : Header q w sig ret) (step : Change q z cs phase) : Header z w sig ret :=
  ⟨by rw [step.same.signatures]; exact h.lookup,h.names,h.entry.grow step.same.env step.preserves⟩

theorem Header.ordinary (h : Header q w sig ret) (ready : Ready q) : Ordinary q.env ret :=
  ready.anchors _ ret h.entry.1

theorem Header.bound (h : Header q w sig ret) (ctx : Context allowed q) : Bounded q sig.params.toList :=
  fun f hit => (ctx.allocated _ _ h.lookup).2 f (Array.mem_toList.mp hit)

theorem Header.result (h : Header q w sig ret) (ready : Ready q) (model : Model q.store σ) : σ sig.result = ret :=
  ((represents_model ready.valid).typeOf _ _).mp h.entry.1 σ model

structure Supported (allowed : Token → Prop) (q : Problem) (w : Work) : Prop where
  header : ∃ f t, Header q w f t
  body : ∃ xs, w.function.body = .statements xs ∧ Blocks.Forms allowed q.env xs

theorem Supported.after (h : Supported allowed q w) (step : Change q z cs phase) : Supported allowed z w := by
  obtain ⟨⟨f,t,h⟩,body⟩ := h
  exact ⟨⟨f,t,h.after step⟩,by rw [step.same.env]; exact body⟩

structure ReadyGroup (allowed : Token → Prop) (q : Problem) : Prop where
  inputs : Context allowed q
  empty : q.pending.isEmpty

theorem ReadyGroup.after (ctx : ReadyGroup allowed q) (h : Change q z cs phase) : ReadyGroup allowed z :=
  ⟨ctx.inputs.after h,h.same.pending.symm ▸ ctx.empty⟩

def initial (w : World) : World :=
  { locals := fun _ => none
    procedures := w.procedures
    introduced := fun _ => false
    indices := fun _ => false
    depth := 0 }

theorem initial_scope {w : Work} : world (w.start ret q) σ = initial (world q σ) := by
  unfold world initial
  congr 1 <;> funext n <;> simp [Work.start,named]

theorem shared (same : Same q z phase) : (world z σ).procedures = (world q σ).procedures := by
  simp [world,same.signatures]

theorem initial_shared (same : Same q z phase) : initial (world z σ) = initial (world q σ) := by
  unfold initial
  rw [shared same]

theorem start {w : Work} (ready : Ready q) : Change q (w.start ret q) [] .group := by
  have next : Ready (w.start ret q) :=
    ⟨ready.valid,ready.boolean,ready.anchors,by simp [Work.start]⟩
  exact ⟨next,rfl,Nat.le_refl _,by simp [Work.start],by simp [Scoped],fun _ h => h⟩

theorem ReadyGroup.begin_ {w : Work} (ctx : ReadyGroup allowed q) (plain : Ordinary q.env ret) :
    Blocks.Entry allowed (w.start ret q) :=
  ⟨ctx.inputs.after (start ctx.inputs.ready),plain,ctx.empty⟩

def config (env : TypeEnv) (binder : Option Ty) (w : Work) (ret : Ty) : Blocks.Config :=
  ⟨w.path,env,binder,ret⟩

def Procedure (env : TypeEnv) (binder : Option Ty) (w : Work) (scope : World) (ds : List Demand) :=
  ∃ f xs, scope.procedures w.decl.name.text = some f ∧ w.function.body = .statements xs ∧
    ∃ locals, Parameters (initial scope) (names w) f.inputs locals ∧
      ∃ out, Blocks.Block (config env binder w f.result) locals xs.toList true out ds

theorem same_procedure (h : Same q z phase) :
    Procedure z.env z.binder? w (world z σ) = Procedure q.env q.binder? w (world q σ) := by
  funext ds
  unfold Procedure
  rw [h.env,h.binder,initial_shared h,shared h]

abbrev RuleOf (env : TypeEnv) (binder : Option Ty) (w : Work) : Rule World Unit :=
  fun scope _ ds => Procedure env binder w scope ds

end ViveProofs.Inference.Bodies.Group
