-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Context

/-! Each actual in a record constructor is ascribed the
    type of the corresponding field. Its value is
    marked as stored for constant evaluation. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

def feed (_ : Unit) (a : Expr) (field : String × Ty) := expectType a field.2 >>= fun _ => stored a

def fieldRule (env : TypeEnv) (path : String) (a : Expr) (ty : Ty) : Rule World Unit :=
  fun w _ => Typed env path w a ty

theorem feed_one (ctx : Context env allowed q) (one : InContext a (typing env a) (basis env allowed))
    (ok : Ordinary env p.2) :
    Defines (unchanged Unit) q (world q) (fieldRule env q.path a p.2) (feed () a p q) := by
  have k := one.ascribed ctx (ctx.matches_.symm ▸ ok)
  have h := Defines.bind (next := fun _ => stored a) (after := Rule.value fun _ => ()) ctx.captures k
    (fun _ _ _ first => stored_ok first.state.ready)
  exact h.congr (by simp [Rule.then,Rule.value,ascribed,fieldRule,typing,and_assoc])

def fill (xs : List Expr) (fs : List (String × Ty)) := Traversal.sequence (fun p => feed () p.1 p.2) (xs.zip fs)

def fieldRules (env : TypeEnv) (path : String) (args : List Expr) (fs : List (String × Ty)) : Rule World Unit :=
  fun w _ => Args env path w args (fs.map Prod.snd)

theorem feed_all (ctx : Context env allowed q) (args : List Expr) (fs : List (String × Ty))
    (same : args.length = fs.length) (ok : ∀ p ∈ fs, Ordinary env p.2)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines (unchanged Unit) q (world q) (fieldRules env q.path args fs) (fill args fs q) := by
  induction args generalizing fs q with
  | nil =>
    cases fs <;> try contradiction
    have h := unit (ctx := world q) (Change.quiet ctx.ready rfl rfl rfl) (fun _ h => h)
    exact h.congr (by simp [Rule.value,fieldRules,nil])
  | cons a rest ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have first := feed_one ctx (recur a (.head _)) (ok f (.head _))
      let more : Rule (World × Unit) Unit := fun g => fieldRules env q.path rest fs g.1
      have next (v z cs) (made : Generated (unchanged Unit) q (world q) (fieldRule env q.path a f.2) v z cs) :
          Defines (unchanged Unit) z (extended (world q) (unchanged Unit) v) more (fill rest fs z) := by
        have tail := ih (ctx.after made.state) fs (Nat.succ.inj same) (fun p h => ok p (.tail _ h)) (fun b h => recur b (.tail _ h))
        rw [same_world made.state.same,made.state.same.path] at tail
        exact tail.congr fun _ _ _ => Iff.rfl
      have h := Defines.bind (next := fun _ => fill rest fs) ctx.captures first next
      exact h.congr (by simp [Rule.then,fieldRule,fieldRules,more,cons])

end ViveProofs.Inference.Bodies.Records
