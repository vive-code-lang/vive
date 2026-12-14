-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Interpret
import ViveProofs.Renderer.Compute
import ViveProofs.Compiler.Plan

/-!
# Checked-integer statements in emitted C

A certificate validates all tokens of the rendered statement against
the operands and control flow of a selected integer plan. Its theorem
executes that text with the scalar C semantics. The result specifies
the target label and the entire outer store.
-/

namespace ViveProofs.Renderer
open Vive.Core Native Arithmetic
open Vive.C.Scalar
variable {store : Store} {addr : Address} {yes no : String} {a b : Int}
variable {args : ScalarC.Operands} {op : IntOp} {p : Integer.CheckedPlan}

/-- The two input expressions denote the corresponding mathematical
    integers after the casts emitted for their source type. The target
    object exists, with the indicated type, and is writable. Its
    previous contents can be uninitialized. -/
structure Reads (store : Store) (addr : Address) (args : ScalarC.Operands)
    (src rhs dst : IntRep) (a b : Int) : Prop where
  left : Eval ((initial store dst).lookup addr) (.cast (.fixed src) args.left) (.fixed src) a
  right : Eval ((initial store dst).lookup addr) (.cast (.fixed rhs) args.right) (.fixed rhs) b
  writable : Writable store addr args.dst dst

theorem cast_range {get : Lookup} (read : Eval get (.cast (.fixed r) x) (.fixed r) a) :
    InRange r a := by
  unfold Eval at read
  rw [Expr.eval] at read
  cases h : x.eval get with
  | none => simp [h] at read
  | some v =>
    simp [h,converted] at read
    rw [← read]
    exact convert_range (.fixed r) _

private theorem block_exec (arithmetic : ¬p.checksSource) (check : ValidCheck p.src p.precheck) (stage : ValidCompute p.src p.compute)
    (same : (p.compute matches .quotient | .remainder _) → p.rightRep = p.src)
    (reads : Reads store addr args p.src p.rightRep p.dst.rep a b) (hd : Representable p.dst)
    (defined : Compiler.run p a b ≠ .undefined) :
    (ScalarC.staged p args yes no).exec addr store = result store addr args.dst p.dst.rep yes no (Compiler.run p a b) := by
  have ha := cast_range reads.left
  have hb := cast_range reads.right
  simp only [Fragment.exec_specified, ScalarC.staged, if_neg arithmetic, List.append_assoc, List.singleton_append]
  rw [execute_append, checks_exec reads.left reads.right ha hb check]
  by_cases refuse : Compiler.rejects p.precheck a b
  · simp [Compiler.run,refuse,result,State.enter]
  simp only [Compiler.run, if_neg refuse] at defined ⊢
  have ok : Compiler.compute p.compute p.src p.dst.rep a b ≠ .undefined :=
    fun h => defined (by rw [h]; rfl)
  rw [List.cons_append, execute_cons, compute_exec same stage reads.left reads.right rfl rfl ha hb ok]
  cases h : Compiler.compute p.compute p.src p.dst.rep a b with
  | undefined => contradiction
  | refused => rfl
  | value n => exact refinements_exec hd (computed_range h) reads.writable

/-- For a selected checked operation, the scalar C program is defined
    and implements its mathematical result, even with an in-place
    destination. -/
theorem block_correct (h : Integer.checkedPlan? op = some p) (same : op.fn ≠ .cast → op.src = op.dst.rep)
    (hd : Representable op.dst) (reads : Reads store addr args op.src op.rightRep op.dst.rep a b) :
    (ScalarC.block p args yes no).exec addr store =
      some (finish store addr args.dst op.dst.rep yes no (meaning op a b)) := by
  have plan := Compiler.plan_correct h same hd (cast_range reads.left) (cast_range reads.right)
  obtain ⟨src,dst,check,stage⟩ := selected_valid h
  have defined : Compiler.run p a b ≠ .undefined := by rw [plan]; cases meaning op a b <;> simp [Compiler.outcome]
  obtain ⟨right,common⟩ := selected_right h
  rw [← src, ← right, ← dst] at reads
  rw [← dst] at hd
  unfold ScalarC.block
  split
  · rename_i zero
    have right := reads.right
    rw [zero.2] at right
    have z := eval_cast_eq (get := (initial store p.dst.rep).lookup addr)
      (eval_literal (t := .u64) (n := 0) (by decide)) (fits_zero (.fixed p.rightRep))
    have eq : b = 0 := by simpa using right.symm.trans z
    subst b
    have bad : Compiler.rejects p.precheck a 0 := by
      cases test : p.precheck <;> simp_all [Integer.CheckedPlan.checksDivisor,Compiler.rejects]
    have fail : meaning op a 0 = none := by
      cases value : meaning op a 0 <;> simp_all [Compiler.run,Compiler.outcome]
    rw [fail]
    rfl
  by_cases cv : p.checksSource
  · have eq : op.fn = .cast := by
      obtain ⟨fn, rep, d⟩ := op
      cases fn <;> simp only [Integer.checkedPlan?, Option.some.injEq] at h <;>
        first | contradiction | subst p <;> first | rfl | contradiction
    simp only [Fragment.exec_specified, ScalarC.staged, if_pos cv, List.append_assoc, List.singleton_append]
    rw [execute_append, source_tests p reads.left (cast_range reads.left)]
    simp only [meaning, eq, ← dst, checked]
    by_cases ok : p.dst.lo ≤ a ∧ a ≤ p.dst.hi
    · have fit : InRange p.dst.rep a := ⟨Int.le_trans hd.1 ok.1, Int.le_trans ok.2 hd.2.2⟩
      have exactCast := eval_cast_eq (dst := .fixed p.dst.rep) reads.left fit
      rw [if_pos ok, execute_cons, assign_temp exactCast, represent_id _ _ fit, execute_cons,
        execute_nil, commit reads.writable fit, if_pos ok]
      rfl
    · rw [if_neg ok,if_neg ok]
      rfl
  · rw [block_exec cv check stage common reads hd defined, plan, result_outcome, dst]

/-- Executing the entire validated C text produces the correct jump and
    external store. Success writes precisely the destination object and
    refusal preserves all objects. Addresses of inputs may alias the
    destination. The parser and target semantics are in Vive.C.Scalar. -/
theorem checked_text (c : ScalarC.Certificate h op x y dst yes no (Vive.C.Scalar.Parser.parseFragment text))
    (same : op.fn ≠ .cast → op.src = op.dst.rep) (hd : Representable op.dst)
    (reads : Reads store addr c.args op.src op.rightRep op.dst.rep a b) :
    execText text addr store =
      some (finish store addr c.args.dst op.dst.rep yes no (meaning op a b)) := by
  simp only [execText, c.parsed]
  exact block_correct c.selected same hd reads

end ViveProofs.Renderer
