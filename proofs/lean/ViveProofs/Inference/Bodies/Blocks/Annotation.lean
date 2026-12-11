-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.State

/-! An explicit local type names a declared contract or the
    current numeric binder. A missing annotation imposes no
    immediate equation on the value. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def OrdinaryNote (env : TypeEnv) (ann : Option Token) :=
  ∀ t, ann = some t → Ordinary env (env.annotation t.text)

def Declared (env : TypeEnv) (binder : Option Ty) (note : Token) :=
  binder = some (env.annotation note.text) ∨
    ∃ n, env.annotation note.text = .named n ∧ (env.declared n ∨ env.isScalar (.named n))

def Accepts (env : TypeEnv) (binder : Option Ty) (ann : Option Token) (t : Ty) :=
  ∀ n, ann = some n → Declared env binder n ∧ t = env.annotation n.text

theorem annotation {n : Token} (ordinary : Ordinary q.env (q.env.annotation n.text)) :
    (Declared q.env q.binder? n ∧ annotated n q = .ok (q.env.annotation n.text) q) ∨
    (¬Declared q.env q.binder? n ∧ ∃ msg, annotated n q = .error msg q) := by
  obtain ⟨⟨name,ty⟩,_⟩ := ordinary
  unfold annotated
  dsimp only [Bind.bind,EStateM.bind,get,getThe,MonadStateOf.get,EStateM.get]
  simp only [ty]
  by_cases generic : q.binder? = some (.named name)
  · refine .inl ⟨.inl (by rw [ty]; exact generic),?_⟩
    simp [generic]; rfl
  by_cases known : q.env.declared name ∨ q.env.isScalar (.named name)
  · refine .inl ⟨.inr ⟨name,ty,known⟩,?_⟩
    simp [TypeEnv.known,generic,known]; rfl
  · refine .inr ⟨by simp [Declared,ty,generic,known],?_⟩
    simp [TypeEnv.known,generic,known]
    exact ⟨_,rfl⟩

abbrev read (ann : Option Token) (e : Expr) := expected? ann >>= fun hint => Elaboration.expression e hint

def Marked (q : Problem) (ann : Option Token) (e : Expr) : Rule World Ty :=
  fun w t ds => Typed q.path w e t ds ∧ Accepts q.env q.binder? ann t

theorem marked (expr : Term allowed e) (ctx : Context allowed q) (note : OrdinaryNote q.env ann) :
    Defines variableRead q (world q) (Marked q ann e) (read ann e q) := by
  cases ann with
  | none =>
    exact (expr.read.value q ctx).congr (by simp [typing,Marked,Accepts,basis])
  | some token =>
    have run : read (some token) e = annotated token >>= expectType e := by
      unfold read expected? expectType
      simp [bind_assoc]
    rw [run]
    change Defines _ _ _ _ (EStateM.bind (annotated token) _ q)
    have ty := note token rfl
    rcases annotation ty with ⟨allowed_,ok⟩|⟨absent,_,err⟩
    · rw [EStateM.bind,ok]
      exact (expr.read.expected.ascribed ctx ty).congr (by simp [ascribed,typing,Marked,Accepts,basis,allowed_])
    · rw [EStateM.bind,err]
      intro σ t ds _ h
      exact absent ((h.2 token rfl).1)

end ViveProofs.Inference.Bodies.Blocks
