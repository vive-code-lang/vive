-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Inference

/-! A required result or input is available before body checking
    when its value is written or eligible for installation.
    Scalars and omitted retained views satisfy this condition. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema Address declarations)
open Declarations (Compatible Proposal Placed)
open Persistence (ReadyWith)

def Scalars (env : TypeEnv) := ∀ t, env.isScalar t → Discovery.Copyable env t

theorem proposal (ok : Compatible s work) (h : Declarations.Required s work a t)
    (eligible : Headers.slot s.plans a = some none → Headers.Allowed s (declarations work) a t) : Proposal s work a t := by
  obtain ⟨ρ,m⟩ := ok
  have read := Declarations.required.mp h _ (Declarations.typing_iff.mpr ⟨ρ,m,rfl⟩)
  rw [Declarations.table,Output.slot] at read
  obtain ⟨ann,slot,eq⟩ := Option.map_eq_some.mp read
  cases ann with
  | none => exact .inr ⟨slot,eligible slot,h⟩
  | some ty =>
    have same : ty = t := (m.1 a ty slot).symm.trans eq
    exact .inl (same ▸ slot)

theorem open_decl {s : Headers.Schema} {w : Work} (plan : s.plans w.decl.name.text = some (Headers.source s.env w)) (hole : Headers.slot s.plans (w.decl.name.text,w.function.params.size) = some none) :
    Persistence.InferredResult s.env w.decl w.function := by
  have result : Headers.sourceResult s.env w = none := by
    simpa [Headers.slot,plan,Headers.source,Headers.annotations] using hole
  unfold Headers.sourceResult at result
  cases opt : w.function.result with
  | some t => simp [opt] at result
  | none => exact ⟨opt,by simpa [opt] using result⟩

theorem open_result (def_ : Placed s w) (hole : Headers.slot s.plans (w.decl.name.text,w.function.params.size) = some none) :
    Persistence.InferredResult s.env w.decl w.function := open_decl def_.plan hole

theorem eligible_view (mem : w ∈ work) (src : Placed s w) (body : Discovery.ViewHeader w.decl w.function)
    (bound : i < w.function.params.size) (missing : w.function.params[i].type = none) (view : w.function.params[i].mode = .view)
    (retained : Discovery.Retained s.env ty) : Headers.Allowed s (declarations work) (w.decl.name.text,i) ty := by
  have access : Headers.mode s.plans (w.decl.name.text,i) = some .view := by
    simp [Headers.mode,src.plan,Headers.source,Headers.sourceParameter,bound,view]
  exact .inr ⟨⟨access,w.decl,Array.mem_map.mpr ⟨w,mem,rfl⟩,rfl,w.function,src.decl,body,bound,missing⟩,retained⟩

theorem eligible (mem : w ∈ work) (src : Placed s w) (scalars : Scalars s.env) (ok : Compatible s work)
    (policy : ReadyWith s.env (Declarations.Required s work) w t) : ReadyWith s.env (Proposal s work) w t := by
  obtain ⟨result,view,params⟩ := policy
  refine ⟨proposal ok result (fun hole => .inl (scalars _ (params (open_result src hole)).1)),?_,?_⟩
  · intro body i b bound missing access
    obtain ⟨ty,known,used⟩ := view body i b bound missing access
    exact ⟨ty,proposal ok known (fun _ => eligible_view mem src body b missing access used),used⟩
  · intro header
    refine ⟨(params header).1,?_⟩
    intro i bound
    obtain ⟨ty,known,scalar⟩ := (params header).2 i bound
    exact ⟨ty,proposal ok known (fun _ => .inl (scalars _ scalar)),scalar⟩

end ViveProofs.Inference.Bodies.Checking
