-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Generate
import ViveProofs.Inference.Bodies.Group.Solve

/-! The ordinary solver checks all record procedures
    together. A unique, permitted joint sequence of
    lexical operand demands characterizes success. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Joint (env : TypeEnv) (binder : Option Ty) (w : World) : List Work → List Demand → Prop
  | nil : Joint env binder w [] []
  | next (head : Authored env binder a w xs) (rest : Joint env binder w tail ys) :
      Joint env binder w (a :: tail) (xs ++ ys)

theorem empty : Joint env binder w [] ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem next : Joint env binder w (a::ws) ds ↔
    ∃ xs ys, Authored env binder a w xs ∧ Joint env binder w ws ys ∧ ds = xs ++ ys := by
  constructor
  · intro h; cases h; exact ⟨_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,head,tail,rfl⟩; exact .next head tail

def language (q : Problem) (ws : List Work) : Rule World Unit :=
  fun w _ => Joint q.env q.binder? w ws

theorem same_joint (h : Same q z phase) (ws : List Work) :
    Joint z.env z.binder? (world z σ) ws = Joint q.env q.binder? (world q σ) ws := by
  induction ws with
  | nil => funext ds; simp [empty]
  | cons a ws ih => funext ds; simp only [next,same_authored h,ih]

theorem same_language (h : Same q z phase) (ws : List Work) :
    language z ws (world z σ) = language q ws (world q σ) := by
  funext v ds
  simp only [language,same_joint h]

theorem list_enabled (work : List Work) (ready : Incoming env allowed q) (active : ∀ w ∈ work, Supported env allowed q w) :
    Defines (ignored _) q (world q) (language q work) (work.mapM infer q) .group := by
  induction work generalizing q with
  | nil =>
    have r := defines_value (decoder := ignored (List Inferred)) (ctx := world q)
      (x := []) (select := fun _ => ()) (Change.quiet ready.ready.inputs.ready rfl rfl rfl).group
      (fun _ h => h) trivial (fun _ => rfl)
    exact r.congr (by simp [Rule.value,language,empty])
  | cons w ws ih =>
    rw [List.mapM_cons]
    let tail : Rule (World × Unit) Unit := fun g => language q ws g.1
    have right (x z cs) (_read : infer w q = .ok x z) (h : Generated (ignored Inferred) q (world q) (law q.env q.binder? w) x z cs .group) :
        Defines (ignored (List Inferred)) z (extended (world q) (ignored Inferred) x) tail
          ((List.cons x <$> ws.mapM infer) z) .group := by
      have more := ih (ready.after h.state) (fun a mem => (active a (.tail _ mem)).after h.state)
      exact (Group.ignore_map (List.cons x) more).congr (by simp [tail,extended,same_language h.state.same])
    have whole := Defines.bind_run (next := fun x => List.cons x <$> ws.mapM infer) ready.ready.inputs.captures
      (procedure ready (active _ (.head _))) right
    exact whole.congr (by simp [Rule.then,tail,language,next,law])

structure Profile (env : TypeEnv) (allowed : Token → Prop) (q : Problem) (work : Array Work) : Prop where
  start : Incoming env allowed q
  rows : ∀ w ∈ work, Supported env allowed q w

abbrev Builds (q : Problem) (work : Array Work) :=
  Defines (ignored _) q (world q) (language q work.toList) (work.mapM infer q) .group

theorem generates (spec : Profile env allowed q work) : Builds q work := by
  unfold Builds
  rw [Array.mapM_eq_mapM_toList]
  apply Group.ignore_map
  exact list_enabled work.toList spec.start (by simpa using spec.rows)

def Solvable (q : Problem) (work : Array Work) := PrincipalType (Alternatives q (world q)) (language q work.toList) q.env ()

theorem solve_iff (spec : Profile env allowed q work) (start : FreshBody q) :
    (∃ rows z, Group.solve work q = .ok rows z) ↔ Solvable q work := by
  have h := Group.ignore_map (fun _ => ()) (generates spec)
  change Defines (unchanged Unit) _ _ _ _ .group at h
  exact Group.masked.symm.trans (h.close_result start)

end ViveProofs.Inference.Bodies.Records
