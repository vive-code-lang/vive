-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Context

/-! With no host declarations the place reader follows
    ordinary record fields. A known receiver can be
    compressed without changing the terms it models. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem ordinary_place (ctx : Context env allowed q) (e : Expr) : place e q = plainPlace env e q := by
  have host : hostPath e q = .ok none q := by
    unfold hostPath
    dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
    simp [ctx.matches_,ctx.layout.hosts,pure,EStateM.pure]
  rw [place.eq_def]
  dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
  simp only [host,ctx.matches_,pure,EStateM.pure]
  rfl

theorem place_name (ctx : Context env allowed q) (n : Token) :
    place (.name n) q = (lookup n >>= fun x => Elaboration.note n.toSite x.var) q := by
  rw [ordinary_place ctx,plainPlace.eq_def]
  rfl

theorem lookup_place (ctx : Context env allowed q) (n : Token) :
    Defines variableRead q (world q) (typing env (.name n) q.path) (place (.name n) q) := by
  rw [place_name ctx]
  let first : Rule World Ty := fun w => Rule.local n.text w.locals
  have find : Defines localRead q (world q) first (lookup n q) := (lookup_defines ctx.ready n).congr fun _ _ _ => Iff.rfl
  have h : Defines variableRead q (world q) (first.then (Rule.value Prod.snd))
      ((lookup n >>= fun x => Elaboration.note n.toSite x.var) q) := by
    apply Defines.bind ctx.captures find
    intro l z cs k
    exact note_var (i := l.var) k.state.ready k.result (fun _ => rfl) n.toSite
  exact h.congr (by
    intro σ t ds
    rw [typing,name_iff]
    constructor
    · rintro ⟨_,_,_,read,⟨rfl,rfl⟩,rfl⟩; simpa using read
    · intro k; exact ⟨t,ds,[],k,⟨rfl,rfl⟩,by simp⟩)

theorem determined (ok : Ready q) (hit : (q.store.typeOf i).1 = some ty) (s msg) :
    ∃ z, known s i msg q = .ok ty z ∧ Change q z [] ∧ ∀ σ, Model q.store σ → Model z.store σ := by
  obtain ⟨u,z,eq,change,keeps,_⟩ := typeOf_stable ok i
  have val := (same_type eq).symm.trans hit
  subst u
  refine ⟨z,?_,change,keeps⟩
  simp [known,Bind.bind,EStateM.bind,eq,pure,EStateM.pure]

def memberRule (env : TypeEnv) (n : Token) : Rule (World × Ty) Ty :=
  fun g ty ds => fieldType env g.2 n.text = some ty ∧ ds = []

theorem member_iff (env : TypeEnv) (n : Token) (path : String) (e : Expr) :
    typing env (.field e n) path = (typing env e path).then (memberRule env n) := by
  funext w ty ds
  apply propext
  constructor
  · intro h; cases h with | field rec k => exact ⟨_,_,[],rec,⟨k,rfl⟩,by simp⟩
  · rintro ⟨_,_,_,rec,⟨k,rfl⟩,rfl⟩; simpa [typing] using Typed.field rec k

def takeField (env : TypeEnv) (n : Token) (ty : Ty) : Solve Var := do
  let some (_,field) := (env.fields ty).find? (·.1 == n.text) | atSite n.toSite "S_TYPE" s!"unknown field {n.text} for {ty}"
  Elaboration.note n.toSite (← fresh (some field))

theorem selectField (ctx : Context env allowed q) (n : Token) (ty : Ty)
    (known_ : ∀ σ, Model q.store σ → (input σ).2 = ty) :
    Defines variableRead q input (memberRule env n) (takeField env n ty q) := by
  unfold takeField
  cases found : (env.fields ty).find? (·.1 == n.text) with
  | none =>
    intro σ t ds m h
    simp [memberRule,fieldType,known_ σ m,found] at h
  | some p =>
    obtain ⟨name,t⟩ := p
    have val : fieldType env ty n.text = some t := by simp [fieldType,found]
    have note_ := (fresh_defines (ctx := input) (want := some t) ctx.ready
      (by simp [ctx.matches_,ctx.layout.found val])).note n.toSite
    exact note_.congr_model (by
      intro σ m u ds
      simp [Rule.anchor,memberRule,known_ σ m,val,eq_comm])

end ViveProofs.Inference.Bodies.Records
