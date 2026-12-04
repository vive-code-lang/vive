-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Variables

/-! An interval search terminates when each continuing path discards
    one side of the midpoint. The array values and the decision
    choosing either side may vary arbitrarily between iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
namespace Symbolic
private def midpoint := Term.bin .add (.input 0) (.bin .shr (.bin .sub (.input 1) (.input 0)) (.lit 1))
private def upperHalf := Term.bin .add midpoint (.lit 1)

private theorem midpoint_bounds {v : Inputs} (h : (v 0).toNat < (v 1).toNat) :
    (v 0).toNat ≤ (midpoint.eval v).toNat ∧ (midpoint.eval v).toNat < (v 1).toNat := by
  have bound := (v 1).toNat_lt
  have order := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt h)
  simp [midpoint,Term.eval,Core.IR.Bin.eval,UInt64.toNat_add,UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow,UInt64.toNat_sub_of_le _ _ order]
  omega

private theorem narrowed {v : Inputs} (h : (v 0).toNat < (v 1).toNat) :
    (v 1).toNat - (upperHalf.eval v).toNat < (v 1).toNat - (v 0).toNat ∧
    (midpoint.eval v).toNat - (v 0).toNat < (v 1).toNat - (v 0).toNat := by
  have lower := midpoint_bounds h
  have high := (v 1).toNat_lt
  simp [upperHalf,Term.eval,Core.IR.Bin.eval,UInt64.toNat_add]
  omega

private def startEnv (lo hi : Binding) := indexed (indexed blank lo 0) hi 1

private def cuts (lo hi : Binding) (env : Environment) :=
  (seen env lo = some upperHalf ∧ seen env hi = some (.input 1)) ∨
  (seen env lo = some (.input 0) ∧ seen env hi = some midpoint)

private instance : Decidable (cuts lo hi e) := by unfold cuts; infer_instance

private def halves (body : Block) (lo hi : Binding) :=
  ∀ t ∈ (followBody (startEnv lo hi) body).final, cuts lo hi t.2

private instance : Decidable (halves body lo hi) := by unfold halves; infer_instance

private theorem interval {e : Scalar} (cmp : stripped e = .compare .less a b false) (left : stripped a = .var lo)
    (right : stripped b = .var hi) (changed : halves body lo hi) : Descent (iteration e body.run) := by
  apply Descent.rank (fun s => (first s hi).toNat - (first s lo).toNat)
  intro s log out step
  obtain ⟨_,_,test,go⟩ := entered step
  obtain ⟨x,y,l,h,lower⟩ := compared cmp left right test
  obtain ⟨again,next⟩ := continues go
  let pair : Inputs := fun i => if i = 0 then x else y
  have scope : Fits pair (startEnv lo hi) s := Fits.index (Fits.index Fits.empty l) h
  obtain ⟨f,hit,ok⟩ := (followBody _ body).covers scope next
  have small := narrowed (v := pair) lower
  rw [starts h,starts l]
  rcases changed _ hit with ⟨a,b⟩|⟨a,b⟩ <;> rw [evaluated ok (kept next l) a,evaluated ok (kept next h) b]
  · exact small.1
  · exact small.2

def interval? (e : Scalar) (body : Block) : Option (PLift (Descent (iteration e body.run))) :=
  match cmp : stripped e with
  | .compare .less a b false =>
    match lhs : stripped a,rhs : stripped b with
    | .var lo,.var hi => if h : halves body lo hi then some ⟨interval cmp lhs rhs h⟩ else none
    | _,_ => none
  | _ => none

end Symbolic

end Termination

end Vive.Compiler.Correspondence.Lexical
