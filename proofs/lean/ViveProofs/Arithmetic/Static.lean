-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.StaticWord
import ViveProofs.Arithmetic.Evaluation

/-! Static rows and Core Reference use the same mathematical operation
    once the operand domain and the lexical integer policy have been selected. -/
namespace ViveProofs.Arithmetic
open Vive.Core Vive.Surface
open Vive.Surface.Frame.StaticWord (Integer Scope)

private theorem check_eq (r : Integer) (path : String) (site : Site) (n : Int) :
    (r.check path site n).toOption = checked r.domain n := by
  by_cases ok : r.domain.lo ≤ n ∧ n ≤ r.domain.hi <;>
    simp [Integer.check, IntDomain.contains, checked, ok, pure, Except.pure, failAt, Except.toOption]

private theorem not_extremum {scope : Scope} {op : Token} {k : IntegerOp} (kind : scope.operator? op = some k) :
    Frame.extremum op.text = false := by
  unfold Frame.extremum
  by_cases lo : op.text = "min" <;> by_cases hi : op.text = "max" <;>
    simp_all [Scope.operator?, IntegerOp.parse?, IntegerOp.shift?]

private theorem unrestricted {r : Integer} (typed : r.ty.intDomain? = some r.domain)
    (ok : Requirements.IntegerLimit.unrestricted.check r.ty = .ok ()) :
    r.domain = IntDomain.full r.rep := by
  by_cases full : r.domain = IntDomain.full r.rep
  · exact full
  have excluded : r.domain.unrestricted = false := by simpa [IntDomain.unrestricted, Integer.rep] using full
  simp [Requirements.IntegerLimit.check, typed, excluded] at ok
  split at ok <;> contradiction

private theorem result_checked (r : Integer) (path : String) (op : Token) (k : Requirements.IntegerLimit)
    (ok : k.check r.ty = .ok ()) (n : Int) :
    (r.result (some k) path op n).toOption = checked r.domain n := by
  simp [Integer.result, ok, check_eq]

private theorem wrapped (r : Integer) (path : String) (op : Token)
    (typed : r.ty.intDomain? = some r.domain)
    (ok : Requirements.IntegerLimit.unrestricted.check r.ty = .ok ()) (n : Int) :
    (r.result (some .unrestricted) path op (represent r.rep n)).toOption = some (represent r.rep n) := by
  rw [result_checked _ _ _ _ ok, unrestricted typed ok]
  exact if_pos (represent_range r.rep n)

/-- Given operands at the selected type, a static application and the
    mathematical Core instruction agree on both success and refusal. -/
theorem static_meaning {scope : Scope} {r : Integer} {op : Token} {k : IntegerOp} {fn : IntFn}
    (kind : scope.operator? op = some k) (code : IntFn.parse? k.fixedOpcode = some fn)
    (typed : r.ty.intDomain? = some r.domain)
    (eligible : ∀ d, Requirements.IntegerLimit.bits? fn = some d → d.check r.ty = .ok ())
    (a b : Int) (path : String) :
    (r.apply (scope.operator? op) path op a b).toOption = meaning ⟨fn, r.rep, r.domain⟩ a b := by
  rw [kind]
  have ordinary := not_extremum kind
  have guard : (b < 0 ∨ (r.rep.width.bits : Int) ≤ b) ↔ ¬ (0 ≤ b ∧ b < (r.rep.bits : Int)) := by
    unfold IntRep.bits
    omega
  cases k <;> simp +decide [IntFn.parse?, IntegerOp.fixedOpcode, IntegerOp.wordOpcode] at code <;> subst fn
  all_goals simp +decide [Integer.apply, ordinary, Frame.StaticWord.limit?, IntegerConstant.operation,
    IntegerOp.wraps, meaning, pure, Except.pure, bind, Except.bind, decode_encode,
    -UInt64.toNat_and, -UInt64.toNat_or, -UInt64.toNat_xor]
  case add | sub | mul =>
    simp [Integer.result, check_eq]
  case div | rem =>
    by_cases zero : b = 0 <;> simp [zero, Integer.result, check_eq, failAt] <;> rfl
  case shiftL | shiftR =>
    have width := eligible .width rfl
    by_cases legal : 0 ≤ b ∧ b < (r.rep.bits : Int) <;>
      simp [guard, legal, failAt, result_checked _ _ _ _ width] <;> rfl
  case band =>
    rw [decode_eq, wrapped _ _ _ typed (eligible .unrestricted rfl)]
    exact congrArg some (represent_and r.rep a b)
  case bor =>
    rw [decode_eq, wrapped _ _ _ typed (eligible .unrestricted rfl)]
    exact congrArg some (represent_or r.rep a b)
  case xor =>
    rw [decode_eq, wrapped _ _ _ typed (eligible .unrestricted rfl)]
    exact congrArg some (represent_xor r.rep a b)
  all_goals exact wrapped _ _ _ typed (eligible .unrestricted rfl) _

/-- Compare the encoded result with Reference, including a signed count
    represented independently of the data. -/
theorem static_reference {scope : Scope} {r : Integer} {op : Token} {k : IntegerOp} {fn : IntFn}
    (kind : scope.operator? op = some k) (code : IntFn.parse? k.fixedOpcode = some fn)
    (typed : r.ty.intDomain? = some r.domain)
    (eligible : ∀ d, Requirements.IntegerLimit.bits? fn = some d → d.check r.ty = .ok ())
    (valid : Representable r.domain) (ha : InRange r.rep a)
    (count : IntRep) (hb : InRange (if fn.shifts then count else r.rep) b) (path : String) :
    (IntOp.mk fn r.rep r.domain).eval (intWord a) (intWord b) =
      (r.apply (scope.operator? op) path op a b).toOption.map intWord := by
  rw [static_meaning kind code typed eligible]
  by_cases shifts : fn.shifts
  · rw [if_pos shifts] at hb
    exact shift_eval _ _ _ shifts valid ha hb
  · rw [if_neg shifts] at hb
    apply eval_eq _ _ _ valid ha
    simpa [IntOp.rightRep, shifts] using hb

end ViveProofs.Arithmetic
