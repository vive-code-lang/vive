-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Templates
import ViveProofs.Surface.Rewrite.Arrays

/-! A numeric scheme's binder takes precedence at each authored
    type position. A dependent position shares the binder of this
    call. Other permitted names fix their own nominal type. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def Intrinsic (env : TypeEnv) (n : String) := n = "Bool" ∧ env.declared n = false

def ScalarName (env : TypeEnv) (n : String) := n = "Bool" ∨ n ∈ env.domains

def Fixed (env : TypeEnv) (visible : Std.HashSet String) (exported : Bool) (n : String) :=
  ScalarName env n ∧ (exported = true → Intrinsic env n ∨ n ∈ visible)

/-- `none` in the plan represents the lexical binder. `some` is
    the exact fixed type expected at every specialization. -/
def Position (allow : String → Prop) (binder : String) (ref : Option TypeRef) (slot : Option Ty) :=
  ∃ token, ref = some (.named token) ∧
    ((token.text = binder ∧ slot = none) ∨ (token.text ≠ binder ∧ allow token.text ∧ slot = some (.named token.text)))

theorem depends (name : Token) (eq : name.text = binder) :
    Position allow binder (some (.named name)) slot ↔ slot = none := by simp [Position, eq]

theorem fixed (name : Token) (diff : name.text ≠ binder) :
    Position allow binder (some (.named name)) slot ↔ allow name.text ∧ slot = some (.named name.text) := by
  simp [Position, diff]

theorem Position.unique (first : Position p b r x) (next : Position q b r y) : x = y := by
  obtain ⟨n, rfl, _⟩ := first
  simp_all [Position]
  by_cases eq : n.text = b <;> simp_all

theorem result_iff (env : TypeEnv) (path : String) (binder : Token) (ref : Option TypeRef) (slot : Option Ty) :
    Elaboration.Templates.resultType env path binder ref = .ok slot ↔ Position (Intrinsic env) binder.text ref slot := by
  cases ref with
  | none => simp [Elaboration.Templates.resultType, failAt, Position]
  | some r =>
    cases r with
    | host _ | result _ _ => simp [Elaboration.Templates.resultType, failAt, Position]
    | named n =>
      by_cases eq : n.text = binder.text
      · rw [depends n eq]
        simp [Elaboration.Templates.resultType, eq, pure_ok]
        exact eq_comm
      rw [fixed n eq]
      simp only [Elaboration.Templates.resultType, beq_iff_eq, eq, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', Intrinsic]
      by_cases bool : n.text = "Bool" ∧ env.declared n.text = false
      · rw [if_pos bool, and_iff_right bool, pure_ok, bool.1]
        exact eq_comm
      · rw [if_neg bool]
        simp [failAt, bool]

theorem declared {env : TypeEnv} (h : n ∈ env.domains) : env.declared n = true := by
  simp [TypeEnv.declared, Std.HashMap.mem_iff_contains.mp h]

theorem ScalarName.type (h : ScalarName env n) : env.asType n = .named n := by
  rcases h with rfl | d
  · simp [TypeEnv.asType]
  · simp [TypeEnv.asType, declared d]

theorem scalar (env : TypeEnv) (n : String) : env.isScalar (env.asType n) = true ↔ ScalarName env n := by
  constructor
  · unfold TypeEnv.asType
    split
    · simp [TypeEnv.isScalar, TypeEnv.domain, ScalarName]
    · split <;> simp [TypeEnv.isScalar, TypeEnv.domain, ScalarName]
  · intro h
    rw [h.type]
    simpa [TypeEnv.isScalar, TypeEnv.domain, ScalarName] using h

theorem ScalarName.valid (h : ScalarName env n) (path : String) (site : Site) :
    validateType env path site (.named n) = .ok () := by
  rcases h with rfl | d
  · simp [validateType, pure_ok]
  · simp [validateType, declared d, pure_ok]

theorem input_iff (env : TypeEnv) (path : String) (binder : Token) (visible : Std.HashSet String)
    (exported : Bool) (p : ParamDecl) (explicit : p.type.isSome) (slot : Option Ty) :
    Elaboration.Templates.inputType env path binder visible exported p = .ok slot ↔
      Position (Fixed env visible exported) binder.text p.type slot := by
  obtain ⟨ref, eq⟩ := Option.isSome_iff_exists.mp explicit
  unfold Elaboration.Templates.inputType
  rw [eq]
  cases ref with
  | host _ | result _ _ =>
    simp [TypeEnv.resolve, TypeEnv.isScalar, TypeEnv.domain, bind_ok, failAt, Position, Functor.map, Except.map]
  | named n =>
    by_cases same : n.text = binder.text
    · rw [depends n same]
      simp [same, pure_ok]
      exact eq_comm
    rw [fixed n same]
    by_cases ok : ScalarName env n.text
    · have good := (scalar env n.text).mpr ok
      rw [ok.type] at good
      simp only [beq_iff_eq, same, ↓reduceIte, TypeEnv.resolve, ok.type, ok.valid, good]
      cases exported <;> simp [Fixed, Intrinsic, ok, Bind.bind, Except.bind, pure, Except.pure, failAt]
      · exact eq_comm
      · simp only [← Std.HashSet.mem_iff_contains]
        split <;> rename_i guard <;> simp [guard]
        exact eq_comm
    · have bad : env.isScalar (env.asType n.text) = false := Bool.eq_false_iff.mpr ((mt (scalar env n.text).mp) ok)
      simp [TypeEnv.resolve, same, bad, bind_ok, failAt, Fixed, ok, Functor.map, Except.map]

/-- Written names and their dependency on the binder are visible
    before checking any body or allocating a solver cell. -/
def Allowed (allow : String → Prop) (binder : String) (ref : Option TypeRef) :=
  ∃ n, ref = some (.named n) ∧ (n.text = binder ∨ allow n.text)

def slot (binder : String) : Option TypeRef → Option Ty
  | some (.named n) => if n.text = binder then none else some (.named n.text)
  | _ => none

theorem position_iff (p : String → Prop) (b : String) (r : Option TypeRef) (s : Option Ty) :
    Position p b r s ↔ Allowed p b r ∧ s = slot b r := by
  cases r with
  | none => simp [Position, Allowed]
  | some r =>
    cases r with
    | host _ | result _ _ => simp [Position, Allowed]
    | named n => by_cases eq : n.text = b <;> simp [Position, Allowed, slot, eq]

theorem Allowed.explicit (h : Allowed p b r) : r.isSome :=
  let ⟨_, eq, _⟩ := h
  eq.symm ▸ rfl

end ViveProofs.Inference.Templates
