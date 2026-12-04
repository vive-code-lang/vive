-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Fields

/-! Record calls select their nominal declaration before
    dispatch to an ordinary procedure of the same name. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

def construct (env : TypeEnv) (n : Token) (args : Array Expr) (ty : Ty) : Solve Var := do
  let fields := env.fields ty
  if fields.size != args.size then atSite n.toSite "S_ARITY" s!"{n.text} expects {fields.size} fields"
  for a in args, (_,field) in fields do
    discard <| expression a (some (← fresh (some field))); stored a
  return ← Elaboration.note n.toSite (← fresh (some ty)) (some (.record ty))

def built (n : Token) (ty : Ty) : Solve Var := do Elaboration.note n.toSite (← fresh (some ty)) (some (.record ty))

theorem constructed (same : (env.fields ty).size = args.size) :
    construct env n args ty = (Traversal.pairs (feed ()) args (env.fields ty) >>= fun _ => built n ty) := by
  unfold construct Traversal.pairs feed expectType built
  simp [same,bind_assoc,discard_then]
  congr 2
  funext a st
  cases Stream.next? st with
  | none => rfl
  | some pair => obtain ⟨⟨k,t⟩,s⟩ := pair; rfl

theorem mismatch (ne : (env.fields ty).size ≠ args.size) (q : Problem) :
    ∃ e z, construct env n args ty q = .error e z := by
  unfold construct
  simp [ne]
  exact ⟨_,_,rfl⟩

theorem construction (start : Ready q) (head : Calls.Named (scope q) t (.record ty)) (hint : Option Var) :
    ∃ z, Change q z [] ∧ (∀ σ, Model q.store σ → Model z.store σ) ∧ z = {q with store := z.store} ∧
      expressionCore (.call t args) hint q = construct q.env t args ty z := by
  rw [expressionCore]
  unfold Calls.generate
  have choose (ty?) (ok : ∀ u, ty? = some u → Ordinary q.env u) :
      (Calls.Scope.select ⟨q.env,q.binder?,q.templates,q.signatures⟩ ty? t).val = .record ty := Bodies.selected head ok
  cases hint with
  | none =>
    refine ⟨q,Change.quiet start rfl rfl rfl,fun _ h => h,rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get,pure,EStateM.pure]
    rw [choose none (by simp)]
    rfl
  | some i =>
    obtain ⟨ty,z,eq,step,model,ordinary⟩ := typeOf_stable start i
    refine ⟨z,step,model,by cases eq; rfl,?_⟩
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    simp only [eq,choose ty ordinary]
    rfl

theorem construct_rule (ctx : Context env allowed q) (hit : constructor? env n.text = some ty)
    (args_ : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call n args) q.path) (construct env n args ty q) := by
  have entry (σ) : resolve env (world q σ) n.text = some ⟨fields env ty,ty⟩ := by rw [resolve,hit]
  by_cases size : (env.fields ty).size = args.size
  · rw [constructed size,Traversal.pairs_sequence]
    have ps := feed_all ctx args.toList (env.fields ty).toList size.symm
      (fun p m => ctx.layout.members ty p (Array.mem_toList.mp m)) (by simpa using args_)
    let spec := fieldRules env q.path args.toList (env.fields ty).toList
    have union_ : Defines variableRead q (world q) (spec.then (Rule.anchor (some ty)))
        ((fill args.toList (env.fields ty).toList >>= fun _ => built n ty) q) := by
      apply Defines.bind ctx.captures ps
      intro _ z _ h
      have good : Ordinary z.env ty := (ctx.after h.state).matches_.symm ▸ ctx.layout.declared hit
      exact (fresh_defines (want := some ty) h.state.ready (by simp [good])).note _ _
    refine union_.congr ?_
    intro σ t ds
    rw [typing,procedure_iff (entry σ)]
    simp [Rule.then,spec,fieldRules,fields,Rule.anchor,and_assoc,eq_comm]
    exact and_comm
  · obtain ⟨e,z,fail⟩ := mismatch (n := n) size q
    rw [fail]
    intro σ t ds _ h
    have len := ((procedure_iff (entry σ)).mp h).2.length
    exact size (by simpa [fields] using len.symm)

theorem record_core (ctx : Context env allowed q) (hit : constructor? env n.text = some ty) (expected : Option Var)
    (args_ : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call n args) q.path) (expressionCore (.call n args) expected q) := by
  obtain ⟨z,step,keep,_,eq⟩ := construction (args := args) ctx.ready (selected ctx.matches_ hit) expected
  rw [eq,ctx.matches_]
  have h := construct_rule (ctx.after step) hit args_
  rw [same_world step.same,step.same.path] at h
  exact h.enter step keep

end ViveProofs.Inference.Bodies.Records
