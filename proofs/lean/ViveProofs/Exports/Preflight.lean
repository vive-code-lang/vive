-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Adapter.Transfer
import Vive.Core.Native.ScalarC.Export
import ViveProofs.Arithmetic.Admission
import ViveProofs.Renderer.Expressions

/-! Incoming C values are in their carrier range. A narrower Vive
    domain is checked by the actual conditions in the public function. -/
namespace ViveProofs.Exports
open Vive.Core Native Native.ScalarC
open Vive.C.Scalar
open Arithmetic (InRange Representable)
open Renderer (Eval Test)

structure Carriers (ds : List IntDomain) (xs : List Int) : Prop where
  length : xs.length = ds.length
  range : ∀ (i : Nat) d, ds[i]? = some d → ∃ n, xs[i]? = some n ∧ InRange d.rep n

def valid (ds : List IntDomain) (xs : List Int) :=
  ds.zipIdx.all fun (d,i) => xs[i]?.any d.contains

private theorem within (v : Option Int) (d : IntDomain) :
    v.any d.contains ↔ ∃ n, v = some n ∧ d.lo ≤ n ∧ n ≤ d.hi := by
  cases v <;> simp [IntDomain.contains]

theorem valid_iff :
    valid ds xs ↔ ∀ (i : Nat) d, ds[i]? = some d → ∃ n, xs[i]? = some n ∧ d.lo ≤ n ∧ n ≤ d.hi := by
  simp only [valid, List.all_eq_true, Prod.forall, List.mem_zipIdx_iff_getElem?,
    within]
  exact ⟨fun h i d => h d i, fun h d i => h i d⟩

variable {get : Lookup} {n : Int}

private theorem one (h : Test get x bad) :
    admitted get (x :: tail) = if bad then some false else admitted get tail := by
  rw [admitted, h]
  cases bad <;> rfl

private theorem lower {d : IntDomain} (fit : InRange d.rep n) (ok : Representable d)
    (input : Eval get (.load (.temp i)) (.fixed d.rep) n) :
    admitted get (((Integer.lowerTest? d).map fun b =>
      .binary .lt (.load (.temp i)) (.cast (.fixed d.rep) (constant b))).toList ++ tail) =
        if n < d.lo then some false else admitted get tail := by
  have typed : InRange d.rep d.lo := ⟨ok.1, Int.le_trans ok.2.1 ok.2.2⟩
  by_cases edge : d.lo = d.rep.lower
  · simp [Integer.lowerTest?, beq_iff_eq, edge, show ¬ n < d.rep.lower from Int.not_lt.mpr fit.1]
  · simpa [Integer.lowerTest?, edge] using one (tail := tail) (Renderer.eval_lower input fit typed)

private theorem upper {d : IntDomain} (fit : InRange d.rep n) (ok : Representable d)
    (input : Eval get (.load (.temp i)) (.fixed d.rep) n) :
    admitted get (((Integer.upperTest? d).map fun b =>
      .binary .gt (.load (.temp i)) (.cast (.fixed d.rep) (constant b))).toList ++ tail) =
        if d.hi < n then some false else admitted get tail := by
  have typed : InRange d.rep d.hi := ⟨Int.le_trans ok.1 ok.2.1, ok.2.2⟩
  by_cases edge : d.hi = d.rep.upper
  · simp [Integer.upperTest?, beq_iff_eq, edge, show ¬ d.rep.upper < n from Int.not_lt.mpr fit.2]
  · simpa [Integer.upperTest?, edge] using one (tail := tail) (Renderer.eval_upper input fit typed)

private theorem checks (fit : InRange d.rep n) (ok : Representable d)
    (input : Eval get (.load (.temp i)) (.fixed d.rep) n) :
    admitted get (tests i d ++ tail) = if d.contains n then admitted get tail else some false := by
  simp only [tests,boundTests,if_neg (Int.not_lt.mpr ok.2.1)]
  rw [List.append_assoc, lower fit ok input, upper fit ok input]
  simp only [IntDomain.contains, Bool.and_eq_true, decide_eq_true_eq]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem interval_checks (rows : List (IntDomain × Nat)) (xs : List Int)
    (ready : ∀ row ∈ rows, ∃ n, xs[row.2]? = some n ∧ InRange row.1.rep n ∧
      Representable row.1 ∧ Eval get (.load (.temp row.2)) (.fixed row.1.rep) n) :
    admitted get (rows.flatMap fun (d,i) => tests i d) =
      some (rows.all fun (d,i) => xs[i]?.any d.contains) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨d, i⟩ := row
    obtain ⟨⟨n, at_, fit, declared, read⟩, tail⟩ := List.forall_mem_cons.mp ready
    simp only [List.flatMap_cons, checks fit declared read, List.all_cons, at_, Option.any_some, ih tail]
    cases d.contains n <;> rfl

variable (img : PublicImage p name unit family)

/-- Each by-value parameter has the width and signedness of its Vive declaration. -/
theorem input_at {i : Nat} (got : img.inputs[i]? = some d) :
    ∃ v, img.adapter.inputs[i]? = some v ∧ v.ty = .fixed d.rep := by
  have types := congrArg (fun l : List CType => l[i]?) img.shape.types
  simp only [List.getElem?_map, got] at types
  exact Option.map_eq_some'.mp types

/-- Every input in the carrier range produces a defined decision. The
    worker is invoked exactly on the declared refined domains. -/
theorem preflight_correct (bound : Carriers img.inputs xs) :
    admitted (img.adapter.lookup xs) img.adapter.checks = some (valid img.inputs xs) := by
  rw [img.shape.checks]
  apply interval_checks
  rintro ⟨d,i⟩ member
  have hit := List.mem_zipIdx_iff_getElem?.mp member
  obtain ⟨v, found, ty⟩ := input_at img hit
  obtain ⟨n, value, fit⟩ := bound.range _ _ hit
  refine ⟨n, value, fit, img.shape.domains d (List.fst_mem_of_mem_zipIdx member), ?_⟩
  simp [Eval, Expr.eval, Adapter.lookup, found, ty, value]

end ViveProofs.Exports
