-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Ground
import ViveProofs.Inference.Headers.Prepared

/-! The source model uses a function name and parameter position for
    each assigned type. Its contracts come from annotations, imports,
    record declarations and numeric schemes. The judgment never
    refers to a solver cell, representative or discovery schedule. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Templates := Std.HashMap String NumericTemplate
structure Schema where
  env : TypeEnv
  templates : Templates
  plans : Index

def Schema.language (s : Schema) : Discovery.Language := ⟨⟨s.env, none, s.templates, {}⟩, initialTags s.env⟩

def schema (q : Problem) : Schema := ⟨q.env, q.templates, index q⟩
def specification (work : Array Work) (env : TypeEnv) (templates : Templates) : Schema :=
  ⟨env, templates, planned work env⟩

theorem prepared_schema (ok : prepare work env ext templates = .ok checker) :
    schema checker.problem = specification work env templates := by
  have info := prepared ok
  have env_ : checker.problem.env = env := info.env
  have ts : checker.problem.templates = templates := congrArg Problem.templates info.same
  simp only [schema, specification, ts, env_, info.rows]

abbrev preparedLanguage (q : Problem) := Discovery.language (PrivateInputs.context q)

/-- A ground procedure has one signature in the assignment. A
    numeric scheme instantiates its binder at each application. -/
inductive Applies (s : Schema) (rows : Environment) (name : Token) : List Ty → Ty → Prop where
  | procedure (ordinary : Calls.Named s.language.calls name .unknown) (found : rows name.text = some g) :
      Applies s rows name (types g) g.result
  | template (head : Calls.Named s.language.calls name (.template f)) (binder : Ty) :
      Applies s rows name (f.parameterTypes.toList.map (·.getD binder)) (f.resultType.getD binder)
  | record (head : Calls.Named s.language.calls name (.record t)) :
      Applies s rows name ((s.env.fields t).toList.map Prod.snd) t
  | conversion (head : Calls.Named s.language.calls name (.conversion t)) (arg : Ty) :
      Applies s rows name [arg] t
  | lanes (head : Calls.Named s.language.calls name .unknown) (absent : rows name.text = none)
      (op : Vive.Core.IR.LaneOp.parse? name.text = some lane) (t : Ty) :
      Applies s rows name (List.replicate (Discovery.arity lane) t) t

theorem procedure (q : Problem) (name : Token) (sig : Signature) :
    Calls.Named (preparedLanguage q).calls name (.procedure sig) ↔
      Calls.Named (schema q).language.calls name .unknown ∧ q.signatures[name.text]? = some sig := by
  simp [Calls.Named, preparedLanguage, Discovery.language, PrivateInputs.context, schema, Schema.language,
    Calls.Scope.numeric, and_assoc]

private theorem lane_name (q : Problem) (name : Token) (σ : Assignment) :
    Calls.Named (preparedLanguage q).calls name .unknown ↔
      Calls.Named (schema q).language.calls name .unknown ∧ values q σ name.text = none := by
  simp [Calls.Named, preparedLanguage, Discovery.language, PrivateInputs.context, schema, Schema.language,
    Calls.Scope.numeric, and_assoc, values]

local macro "same_head " h:ident : tactic => `(tactic|
  simpa only [Calls.Named, Calls.Scope.numeric, schema, Schema.language, preparedLanguage,
    Discovery.language, PrivateInputs.context] using $h)

theorem contract_eq (q : Problem) (σ : Assignment) :
    Discovery.Contract (preparedLanguage q) σ = Applies (schema q) (values q σ) := by
  funext name ts res
  apply propext
  constructor
  · intro h
    cases h with
    | lanes head op _ =>
      obtain ⟨ok, absent⟩ := (lane_name q name σ).mp head
      exact .lanes ok absent op _
    | procedure head =>
      obtain ⟨ok, found⟩ := (procedure ..).mp head
      rw [← read_types]
      exact Applies.procedure ok (by simp [values, found])
    | @template f head b =>
      have found : Calls.Named (schema q).language.calls name (.template f) := by same_head head
      exact .template found b
    | @record ty head =>
      have found : Calls.Named (schema q).language.calls name (.record res) := by same_head head
      exact .record found
    | @conversion ty head b =>
      have found : Calls.Named (schema q).language.calls name (.conversion res) := by same_head head
      exact .conversion found b
  · intro h
    cases h with
    | lanes head absent op _ => exact .lanes ((lane_name q name σ).mpr ⟨head, absent⟩) op _
    | procedure ordinary found =>
      obtain ⟨sig, raw, rfl⟩ := Option.map_eq_some.mp found
      rw [read_types]
      exact .procedure ((procedure ..).mpr ⟨ordinary, raw⟩)
    | @template f head b =>
      have found : Calls.Named (preparedLanguage q).calls name (.template f) := by same_head head
      exact .template found b
    | @record ty head =>
      have found : Calls.Named (preparedLanguage q).calls name (.record res) := by same_head head
      exact .record found
    | @conversion ty head b =>
      have found : Calls.Named (preparedLanguage q).calls name (.conversion res) := by same_head head
      exact .conversion found b

theorem block_env (h : Discovery.Block l hs r Γ body Δ) (eq : l.calls.env = k.calls.env) :
    Discovery.Block k hs r Γ body Δ := by
  induction h using Discovery.Block.rec (motive_1 := fun g t d _ => Discovery.Step k hs r g t d) with
  | bind init anchor => exact .bind init (by simpa only [Discovery.annotation, ← eq] using anchor)
  | capture init => exact .capture init
  | ret v => exact .ret v
  | bare => exact .bare
  | transfer => exact .transfer
  | branch cond _ _ left right => exact .branch cond left right
  | loop cond _ inside => exact .loop cond inside
  | count bound _ inside => exact .count bound inside
  | nested _ inside => exact .nested inside
  | nil => exact .nil
  | cons _ _ left right => exact .cons left right

def code (d : Decl) : Option (Array Stmt) := do
  let .function fn := d.value | none
  let .statements body := fn.body | none
  return body

theorem participant_iff (q : Problem) (d : Decl) (body : Array Stmt) (sig : Signature) :
    Discovery.participant (preparedLanguage q) d = some (body, sig) ↔
      code d = some body ∧ q.signatures[d.name.text]? = some sig := by
  unfold Discovery.participant code
  cases d.value <;> simp
  rename_i fn
  cases fn.body <;> simp [preparedLanguage, Discovery.language, PrivateInputs.context, and_comm, and_assoc, Option.bind_eq_some]

def BodyWith (s : Schema) (calls : Discovery.Contracts) (rows : Environment) (d : Decl) :=
  ∀ body sig, code d = some body → rows d.name.text = some sig →
    ∃ final, Discovery.Block s.language calls sig.result (lexical sig) body.toList final

def Body (s : Schema) (rows : Environment) := BodyWith s (Applies s rows) rows

theorem body_iff (q : Problem) (σ : Assignment) (d : Decl) :
    Discovery.requirement (preparedLanguage q) d σ ↔ Body (schema q) (values q σ) d := by
  constructor
  · intro h body sig src row
    obtain ⟨f, found, rfl⟩ := Option.map_eq_some.mp row
    obtain ⟨names, b⟩ := h _ _ ((participant_iff ..).mpr ⟨src, found⟩)
    rw [contract_eq, ← read_lexical] at b
    exact ⟨names, block_env b rfl⟩
  · intro h body sig part
    obtain ⟨src, row⟩ := (participant_iff ..).mp part
    obtain ⟨names, b⟩ := h body (read σ sig) src (by simp [values, row])
    rw [← contract_eq, read_lexical] at b
    exact ⟨names, block_env b rfl⟩

/-- Ground source models of the monomorphic discovery problem.
    All occurrences use the same position of a declaration. -/
def Models (s : Schema) (ds : Array Decl) (ρ : Family) :=
  Respects s.plans ρ ∧ ∀ d ∈ ds, Body s (assignment s.plans ρ) d

theorem models_iff (catalog : Catalog q) (ds : Array Decl) (ρ : Family) :
    Models (schema q) ds ρ ↔ ∃ σ, Discovery.Satisfies q ds σ ∧ Realizes q σ ρ := by
  constructor
  · rintro ⟨initial, bodies⟩
    obtain ⟨σ, sat, same⟩ := catalog.realize initial
    refine ⟨σ, ⟨sat, ?_⟩, same⟩
    intro d mem
    rw [body_iff, same.values]
    exact bodies d mem
  · rintro ⟨σ, ⟨init, all⟩, same⟩
    refine ⟨same.respects catalog.frame init, ?_⟩
    intro d mem
    have h := (body_iff ..).mp (all d mem)
    rw [same.values] at h
    exact h

def Compatible (s : Schema) (ds : Array Decl) := ∃ ρ, Models s ds ρ
def Determines (s : Schema) (ds : Array Decl) (a : Address) (t : Ty) := ∀ ρ, Models s ds ρ → ρ a = t

theorem compatible_iff (h : Catalog q) (ds : Array Decl) :
    Compatible (schema q) ds ↔ ∃ σ, Discovery.Satisfies q ds σ :=
  ⟨fun ⟨ρ, m⟩ => let ⟨σ, sat, _⟩ := (models_iff h ds ρ).mp m; ⟨σ, sat⟩,
    fun ⟨σ, sat⟩ => ⟨_, (models_iff h ..).mpr ⟨σ, sat, projection q σ⟩⟩⟩

theorem determines_iff (h : Catalog q) (ref : reference q a = some i) :
    Determines (schema q) ds a ty ↔ Discovery.Forced q ds i ty := by
  constructor
  · intro all σ sat
    have model := (models_iff h ..).mpr ⟨σ, sat, projection q σ⟩
    exact (projection q σ a i ref).trans (all _ model)
  · intro all ρ model
    obtain ⟨σ, m, map⟩ := (models_iff h ds ρ).mp model
    exact (map a i ref).symm.trans (all _ m)

end ViveProofs.Inference.Headers
