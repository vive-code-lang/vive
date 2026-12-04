-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Group.Function
import ViveProofs.Inference.Bodies.Principal

/-! Every body in a monomorphic group is interpreted in the same
    ground table. Lexical locals are private to each declaration.
    The generated store represents the conjunction of their rules. -/
namespace ViveProofs.Inference.Bodies.Group
open Vive.Surface Vive.Surface.Elaboration Unification

inductive Joint (env : TypeEnv) (binder : Option Ty) (w : World) : List Work → List Demand → Prop
  | nil : Joint env binder w [] []
  | next (head : Procedure env binder a w xs) (rest : Joint env binder w tail ys) :
      Joint env binder w (a :: tail) (xs ++ ys)

theorem empty : Joint env binder w [] ds ↔ ds = [] := by
  constructor <;> intro h <;> cases h <;> constructor

theorem next : Joint env binder w (a::ws) ds ↔
    ∃ xs ys, Procedure env binder a w xs ∧ Joint env binder w ws ys ∧ ds = xs ++ ys := by
  constructor
  · intro h; cases h; exact ⟨_,_,by assumption,by assumption,rfl⟩
  · rintro ⟨_,_,head,tail,rfl⟩; exact .next head tail

def language (q : Problem) (ws : List Work) : Rule World Unit :=
  fun w _ => Joint q.env q.binder? w ws

theorem same_joint (h : Same q z phase) (ws : List Work) :
    Joint z.env z.binder? (world z σ) ws = Joint q.env q.binder? (world q σ) ws := by
  induction ws with
  | nil => funext ds; simp [empty]
  | cons a ws ih => funext ds; simp only [next,same_procedure h,ih]

theorem same_language (h : Same q z phase) (ws : List Work) :
    language z ws (world z σ) = language q ws (world q σ) := by
  funext v ds
  simp only [language,same_joint h]

theorem ignore_map {action : Solve α} (f : α → β)
    (h : Defines (ignored α) q ctx spec (action q) phase) :
    Defines (ignored β) q ctx spec ((f <$> action) q) phase := by
  change Defines _ _ _ _ (EStateM.map f action q) _
  rw [EStateM.map]
  cases run : action q <;> rw [run] at h
  case error => exact h
  obtain ⟨cs,t⟩ := h
  exact ⟨cs,t.state,trivial,t.sound,t.complete⟩

/-- Each declaration has its available contract at the point where
    the solver reaches it. The body may refine subsequent headers. -/
def Enabled (allowed : Token → Prop) (q : Problem) : List Work → Prop
  | [] => True
  | w::ws => Supported allowed q w ∧ ∀ row z cs, infer w q = .ok row z → Change q z cs .group → Enabled allowed z ws

theorem enabled (work : List Work) (all : ∀ w ∈ work, Supported allowed q w) : Enabled allowed q work := by
  induction work generalizing q with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨all w (.head _),fun _ _ _ _ step => ih (fun a mem => (all a (.tail _ mem)).after step)⟩

theorem list_enabled (work : List Work) (ready : ReadyGroup allowed q) (active : Enabled allowed q work) :
    Defines (ignored _) q (world q) (language q work) (work.mapM infer q) .group := by
  induction work generalizing q with
  | nil =>
    have r := defines_value (decoder := ignored (List Inferred)) (ctx := world q)
      (x := []) (select := fun _ => ()) (Change.quiet ready.inputs.ready rfl rfl rfl).group
      (fun _ h => h) trivial (fun _ => rfl)
    exact r.congr (by simp [Rule.value,language,empty])
  | cons w ws ih =>
    rw [List.mapM_cons]
    let tail : Rule (World × Unit) Unit := fun g => language q ws g.1
    have right (x z cs) (read : infer w q = .ok x z) (h : Generated (ignored Inferred) q (world q) (RuleOf q.env q.binder? w) x z cs .group) :
        Defines (ignored (List Inferred)) z (extended (world q) (ignored Inferred) x) tail
          ((List.cons x <$> ws.mapM infer) z) .group := by
      have more := ih (ready.after h.state) (active.2 x z cs read h.state)
      exact (ignore_map (List.cons x) more).congr (by simp [tail,extended,same_language h.state.same])
    have whole := Defines.bind_run (next := fun x => List.cons x <$> ws.mapM infer) ready.inputs.captures
      (procedure ready active.1) right
    exact whole.congr (by simp [Rule.then,tail,language,next,RuleOf])

theorem list_group (work : List Work) (ready : ReadyGroup allowed q) (all : ∀ w ∈ work, Supported allowed q w) :
    Defines (ignored _) q (world q) (language q work) (work.mapM infer q) .group :=
  list_enabled work ready (enabled work all)

structure Profile (allowed : Token → Prop) (q : Problem) (work : Array Work) : Prop where
  start : ReadyGroup allowed q
  rows : ∀ w ∈ work, Supported allowed q w

abbrev Builds (q : Problem) (work : Array Work) :=
  Defines (ignored _) q (world q) (language q work.toList) (work.mapM infer q) .group

theorem generates_enabled {work : Array Work} (ready : ReadyGroup allowed q) (active : Enabled allowed q work.toList) :
    Defines (ignored _) q (world q) (language q work.toList) (work.mapM infer q) .group := by
  rw [Array.mapM_eq_mapM_toList]
  apply ignore_map
  exact list_enabled work.toList ready active

theorem generates (spec : Profile allowed q work) :
    Defines (ignored _) q (world q) (language q work.toList) (work.mapM infer q) .group :=
  generates_enabled spec.start (enabled work.toList (by simpa using spec.rows))

theorem consistent (spec : Profile allowed q work) :
    (∃ rows z, work.mapM infer q = .ok rows z) ↔
      ∃ w ds, Alternatives q (world q) w ∧ Joint q.env q.binder? w work.toList ds := by
  rw [possible (generates spec)]
  simp [Solution,language]

theorem principal (spec : Profile allowed q work) (run : work.mapM infer q = .ok rows z) :
    ∃ cs, z.constraints.toList = q.constraints.toList ++ cs ∧ ∀ w ds,
      (Alternatives q (world q) w ∧ Joint q.env q.binder? w work.toList ds) ↔
        ∃ free, let σ := z.store.forest.resolve free; world q σ = w ∧ demands σ cs = ds := by
  have built := generates spec
  rw [run] at built
  obtain ⟨cs,h⟩ := built
  refine ⟨cs,h.state.checks,?_⟩
  intro w ds
  have full := solutions (w := w) (ds := ds) (t := ()) h spec.start.inputs.captures
  simpa [Solution,language,ResolvesTo,ignored] using full

theorem parameters (spec : Profile allowed q work) (run : work.mapM infer q = .ok rows z) :
    SignatureAnswers q (language q work.toList) z := by
  have built := generates spec
  rw [run] at built
  obtain ⟨cs,h⟩ := built
  exact signature_answers h spec.start.inputs.captures

end ViveProofs.Inference.Bodies.Group
