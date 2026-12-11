-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Templates
import ViveProofs.Surface.Rewrite.Arrays

/-! A numeric scheme's binder takes precedence at each authored
    type position. A dependent position shares the binder of this
    call. Fixed names resolve in the declaration's type environment. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def Intrinsic (env : TypeEnv) (n : String) := (n = "Bool" ∨ n = "bool") ∧ env.declared n = false

theorem Intrinsic.type (h : Intrinsic env n) : env.asType n = .named "Bool" := by
  obtain ⟨name,free⟩ := h
  rcases name with rfl | rfl <;>
    simp [TypeEnv.asType,Vive.Surface.Intrinsic.lookup?,Vive.Surface.Intrinsic.boolean,Vive.Surface.Intrinsic.Binding.type,free]

def NumericName (env : TypeEnv) (n : String) :=
  ∃ k, env.asType n = .named k ∧
    (k ∈ env.domains ∨ ∃ d, Vive.Surface.Intrinsic.lookup? k env.declared = some (.integer d))

def ScalarName (env : TypeEnv) (n : String) := env.asType n = .named "Bool" ∨ NumericName env n

def Fixed (env : TypeEnv) (visible : Std.HashSet String) (exported : Bool) (n : String) :=
  let k := (env.asType n).spelling
  ScalarName env n ∧ (exported = true → env.declared k = false ∨ k ∈ visible)

theorem numeric (env : TypeEnv) (n : String) : (env.domain (env.asType n)).isSome = true ↔ NumericName env n := by
  unfold NumericName
  cases t : env.asType n <;> simp [TypeEnv.domain]
  rename_i k
  rw [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?]
  cases env.domains[k]? <;> simp
  cases hit : Vive.Surface.Intrinsic.lookup? k env.declared with
  | none => simp
  | some b => cases b <;> simp

theorem scalar (env : TypeEnv) (n : String) : env.isScalar (env.asType n) = true ↔ ScalarName env n := by
  simp [TypeEnv.isScalar,ScalarName,numeric]

theorem scalar_valid (h : env.isScalar ty) (path : String) (site : Site) :
    validateType env path site ty = .ok () := by
  cases ty <;> first
    | solve | simp [TypeEnv.isScalar,TypeEnv.domain] at h
    | simp [validateType,TypeEnv.known,h,pure_ok]

/-- Written names and their dependency on the binder are visible
    before checking any body or allocating a solver cell. -/
def Allowed (allow : String → Prop) (binder : String) (ref : Option TypeRef) :=
  ∃ n, ref = some (.named n) ∧ (n.text = binder ∨ allow n.text)

def slot (env : TypeEnv) (binder : String) : Option TypeRef → Option Ty
  | some (.named n) => if n.text = binder then none else some (env.asType n.text)
  | _ => none

/-- `none` in the plan represents the lexical binder. `some` is
    the exact fixed type expected at every specialization. -/
def Position (env : TypeEnv) (allow : String → Prop) (binder : String) (ref : Option TypeRef) (t : Option Ty) :=
  Allowed allow binder ref ∧ t = slot env binder ref

theorem depends (name : Token) (eq : name.text = binder) :
    Position env allow binder (some (.named name)) t ↔ t = none := by simp [Position,Allowed,slot,eq]

theorem fixed (name : Token) (diff : name.text ≠ binder) :
    Position env allow binder (some (.named name)) t ↔ allow name.text ∧ t = some (env.asType name.text) := by
  simp [Position,Allowed,slot,diff]

theorem Position.unique (first : Position env p b r x) (next : Position env q b r y) : x = y :=
  first.2.trans next.2.symm

theorem result_iff (env : TypeEnv) (path : String) (binder : Token) (ref : Option TypeRef) (t : Option Ty) :
    Elaboration.Templates.resultType env path binder ref = .ok t ↔ Position env (Intrinsic env) binder.text ref t := by
  cases ref with
  | none => simp [Elaboration.Templates.resultType,failAt,Position,Allowed]
  | some r =>
    cases r with
    | host _ | result _ _ => simp [Elaboration.Templates.resultType,failAt,Position,Allowed]
    | named n =>
      by_cases eq : n.text = binder.text
      · rw [depends n eq]
        simp [Elaboration.Templates.resultType,eq,pure_ok]
        exact eq_comm
      rw [fixed n eq]
      simp only [Elaboration.Templates.resultType,beq_iff_eq,eq,↓reduceIte,Bool.and_eq_true,
        Bool.not_eq_true',Vive.Surface.Intrinsic.boolean,Bool.or_eq_true]
      by_cases ok : Intrinsic env n.text
      · rw [and_iff_right ok,ok.type]
        unfold Intrinsic at ok
        rw [if_pos ok,pure_ok]
        exact eq_comm
      · simp only [ok,false_and]
        unfold Intrinsic at ok
        simp [ok,failAt]

theorem input_iff (env : TypeEnv) (path : String) (binder : Token) (visible : Std.HashSet String)
    (exported : Bool) (p : ParamDecl) (explicit : p.type.isSome) (t : Option Ty) :
    Elaboration.Templates.inputType env path binder visible exported p = .ok t ↔
      Position env (Fixed env visible exported) binder.text p.type t := by
  obtain ⟨ref,eq⟩ := Option.isSome_iff_exists.mp explicit
  unfold Elaboration.Templates.inputType
  rw [eq]
  cases ref with
  | host _ | result _ _ =>
    simp [TypeEnv.resolve,TypeEnv.isScalar,TypeEnv.domain,bind_ok,failAt,Position,Allowed,Functor.map,Except.map]
  | named n =>
    by_cases same : n.text = binder.text
    · rw [depends n same]
      simp [same,pure_ok]
      exact eq_comm
    rw [fixed n same]
    by_cases ok : ScalarName env n.text
    · have good := (scalar env n.text).mpr ok
      have valid := scalar_valid good path p.name.toSite
      obtain ⟨k,shape⟩ : ∃ k, env.asType n.text = .named k := by
        rcases ok with h | ⟨k,h,_⟩ <;> exact ⟨_,h⟩
      simp only [beq_iff_eq,same,↓reduceIte,TypeEnv.resolve,valid,good]
      cases exported <;> simp [Fixed,ok,shape,Ty.spelling,Bind.bind,Except.bind,pure,Except.pure,failAt]
      · exact eq_comm
      · rw [Std.HashSet.mem_iff_contains]
        cases env.declared k <;> cases visible.contains k <;> simp [eq_comm]
    · have bad : env.isScalar (env.asType n.text) = false := Bool.eq_false_iff.mpr ((mt (scalar env n.text).mp) ok)
      simp [TypeEnv.resolve,same,bad,bind_ok,failAt,Fixed,ok,Functor.map,Except.map]

theorem Allowed.explicit (h : Allowed p b r) : r.isSome :=
  let ⟨_,eq,_⟩ := h
  eq.symm ▸ rfl

end ViveProofs.Inference.Templates
