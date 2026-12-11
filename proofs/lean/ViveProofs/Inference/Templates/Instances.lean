-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Gather
import ViveProofs.Inference.Templates.Substitution

/-! Each collected plan has an authored declaration. Closing that
    declaration at a numeric argument produces exact nominal input
    and output types. A fixed Bool result is independent of the
    argument used in the binder positions. -/

namespace ViveProofs.Inference.Templates

open Vive.Surface Vive.Surface.Elaboration

open ViveProofs.Surface
open Rewrite (Optional Paired)
open Elaboration.Templates (instantiate)

def Named (env : TypeEnv) (a : Ty) := env.asType a.spelling = a

theorem named_domain (h : (env.domain a).isSome) : Named env a := by
  cases a <;> simp [TypeEnv.domain] at h
  rename_i n
  unfold Named TypeEnv.asType
  simp only [Ty.spelling]
  cases cell : env.domains[n]? with
  | some d =>
    have declared : env.declared n := by simp [TypeEnv.declared,Std.HashMap.contains_eq_isSome_getElem?,cell]
    simp [Vive.Surface.Intrinsic.lookup?,declared]
  | none =>
    cases hit : Vive.Surface.Intrinsic.lookup? n env.declared with
    | none => simp [cell,hit] at h
    | some b => cases b <;> simp [cell,hit,Vive.Surface.Intrinsic.Binding.type] at *

private theorem specialize_ref {arg : Ty} (named : Named env arg) (allow : Allowed rule b ref)
    (update : Optional (Reference b arg) ref out) :
    out.map env.resolve = some ((slot env b ref).getD arg) := by
  rw [← (optional_iff ..).mp update]
  obtain ⟨n, rfl, valid⟩ := allow
  by_cases eq : n.text = b
  · simp [slot, Elaboration.Templates.typeRef, TypeRef.mapNamesM, Elaboration.Templates.substitute, eq, TypeEnv.resolve]
    exact named
  · simp [slot, Elaboration.Templates.typeRef, TypeRef.mapNamesM, Elaboration.Templates.substitute, eq, TypeEnv.resolve]

def inputTypes (t : NumericTemplate) (arg : Ty) := t.parameterTypes.map (·.getD arg)
def outputType (t : NumericTemplate) (arg : Ty) := t.resultType.getD arg

def ClosedTypes (env : TypeEnv) (t : NumericTemplate) (arg : Ty) (fn : FunctionDecl) :=
  fn.params.size = t.parameterTypes.size ∧ (∀ p ∈ fn.params, p.mode = .value) ∧
    fn.params.map (fun p => p.type.map env.resolve) = (inputTypes t arg).map some ∧
    fn.result.map env.resolve = some (outputType t arg)

private theorem positions (named : Named env arg) (h : Valid env pub d fn b)
    (params : Paired (Retyped b.text arg) fn.params ps) (result : Optional (Reference b.text arg) fn.result ret) :
    ClosedTypes env (plan env path d fn b) arg {fn with params := ps, result := ret} := by
  have output := specialize_ref named h.2.1 result
  refine ⟨by simpa only [plan, Array.size_map] using params.1.symm, ?_, ?_, output⟩
  · intro q mem
    obtain ⟨p, m, eq⟩ := params.mem_right mem
    rw [← eq.2.1]
    exact (h.2.2 p m).1
  change ps.map (fun p => p.type.map env.resolve) = _
  simp only [inputTypes, plan, Array.map_map, Function.comp_def]
  refine Array.ext (by simpa using params.1.symm) ?_
  intro i l r
  have left : i < fn.params.size := by simpa using r
  have right : i < ps.size := by simpa using l
  have val := (params.2 _ left right).2.2.2
  have accept := (h.2.2 _ (Array.getElem_mem left)).2
  simp only [Array.getElem_map]
  exact specialize_ref named accept val

def Specialized (env : TypeEnv) (t : NumericTemplate) (arg : Ty) (name : String) (out : Decl) :=
  Instance t arg name out ∧ ∃ fn, out.value = .function fn ∧ ClosedTypes env t arg fn

theorem Authored.close (h : Authored units env pub key t) (arg : Named env a) (name : String) :
    ∃ d, instantiate t a name = .ok d ∧ Specialized env t a name d := by
  obtain ⟨u, _, src, _, _, fn, b, value, good, rfl⟩ := h
  obtain ⟨body, form⟩ := good.1.2.2
  let tmpl := plan env u.1 src fn b
  obtain ⟨d, emit⟩ := (instantiate_possible tmpl a name).mpr ⟨fn, body, value, form⟩
  have spec := (instantiate_iff ..).mp emit
  refine ⟨d, emit, spec, ?_⟩
  obtain ⟨g, _, same, _, ps, result, stmts, params, ret, _, rfl⟩ := spec
  cases DeclValue.function.inj (same.symm.trans value)
  exact ⟨_, rfl, positions arg good params ret⟩

theorem specialize {key : String} (collect : Elaboration.Templates.collect units env pub = .ok ts)
    (head : ts[key]? = some t) (numeric : (env.domain arg).isSome) (name : String) :
    ∃ out, instantiate t arg name = .ok out ∧ Specialized env t arg name out :=
  (collected collect head).close (named_domain numeric) name

/-- A binder position is replaced by the argument and a closed
    position keeps its original type. Positions outside the arity
    remain absent. -/
theorem ClosedTypes.input (h : ClosedTypes env t arg fn) (i : Nat) :
    fn.params[i]?.bind (fun p => p.type.map env.resolve) = t.parameterTypes[i]?.map (·.getD arg) := by
  have e := congrArg (fun xs : Array (Option Ty) => xs[i]?.join) h.2.2.1
  simp only [Array.getElem?_map, inputTypes] at e
  cases p : fn.params[i]? <;> cases q : t.parameterTypes[i]? <;> simp_all

theorem ClosedTypes.fixed_result (h : ClosedTypes env t arg fn) (fixed : t.resultType = some ty) :
    fn.result.map env.resolve = some ty := by simpa [outputType, fixed] using h.2.2.2

theorem ClosedTypes.binder_result (h : ClosedTypes env t arg fn) (bound : t.resultType = none) :
    fn.result.map env.resolve = some arg := by simpa [outputType, bound] using h.2.2.2

end ViveProofs.Inference.Templates
