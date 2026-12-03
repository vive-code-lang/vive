-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Product
import ViveProofs.Renderer.Motion.Known
import ViveProofs.Renderer.Motion.Produced
import ViveProofs.Renderer.Product.Wide

/-! In a live counted lap the old loop condition is true. Together
    with the checked bound on the product, this fixes the high half
    before execution reaches an eliminated overflow test. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Words (number)
variable {c : Clock} {a : Address} {s : Store} {f : Fragment} {p : ProductBound}

private theorem Pace.upper (pace : Pace c .body a s seed bound n k) : (value c seed k).toNat ≤ bound.toNat := by
  have cmp : c.cmp.eval (value c seed k) bound = true :=
    (test_at pace.count pace.end_).trans (decide_eq_true (pace.inside (by decide)))
  cases inc : c.inclusive <;>
    simp [Clock.cmp,Forward.cmp,inc,Vive.Core.IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le] at cmp <;> omega

private theorem high {x y : Expr} {read : Lookup} {i j : UInt64} (lhs : x.eval read = some (number i)) (rhs : y.eval read = some (number j)) (h : i.toNat*j.toNat < 2^64) :
    (WordProduct.high (WordProduct.full x y)).eval read = some (number 0) := by
  have zero : Product.upper i j = 0 := by
    change UInt64.ofNat (i.toNat*j.toNat / 2^64) = 0
    rw [Nat.div_eq_of_lt h]
    rfl
  have val := Product.high (Product.full lhs rhs)
  rwa [zero] at val

theorem productZero (held : Timed (p.clock.mark .body) a s)
    (lim : p.clock.limit = Motion.literal p.limit) (fit : p.factor.toNat * p.limit.toNat < 2^64) :
    p.expr.eval (Motion.get a s) = some (number 0) := by
  obtain ⟨seed,stop,n,k,pace⟩ := held
  have bound := pace.limit
  rw [lim,Motion.constant] at bound
  have eq : p.limit.toNat = stop.toNat := Int.ofNat_inj.mp (congrArg Number.val (Option.some.inj bound))
  have inside := pace.upper
  rw [←eq] at inside
  have ok := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p.factor.toNat inside) fit
  have v : (readWord p.clock.index).eval (Motion.get a s) = some (number (value p.clock seed k)) := Motion.load pace.index
  unfold ProductBound.expr
  dsimp only
  cases p.left
  · exact high v (Motion.constant _) (by rwa [Nat.mul_comm])
  · exact high (Motion.constant _) v ok

theorem bounded (given : bounded? time w (.transfer f) = some m) (held : Timed time w.address s)
    (typed : Peeling.Declared w s) (ran : f.exec w.address s = some out) : Motion.Stored w.address out.store m := by
  obtain ⟨⟨p,ok⟩,_,rfl⟩ := Option.map_eq_some'.mp given
  obtain ⟨rfl,limit,fit,dst,same⟩ := ok
  cases Block.transfer.inj same
  obtain ⟨v,read,wrote⟩ := Motion.assigned_value typed dst ran
  have eq := productZero held limit fit
  cases Option.some.inj (eq.symm.trans read)
  apply (Motion.fixed_cell _).mpr
  simpa [number] using wrote

end ViveProofs.Renderer.Ordered
