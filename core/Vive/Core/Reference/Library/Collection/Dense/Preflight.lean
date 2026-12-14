-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A caller can compare a word argument with a vector's live length
    before invoking the modeled worker. Track that order independently
    of the worker's reply. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Preflight
open Adapter

def position (n size : Nat) : Ordering :=
  if n < size then .lt else if n = size then .eq else .gt

theorem earlier : position n size = .lt ↔ n < size := by
  unfold position; split <;> simp_all; split <;> simp_all

theorem same : position n size = .eq ↔ n=size := by unfold position; split <;> simp_all; omega
theorem past : position n size = .gt ↔ size<n := by unfold position; split <;> simp_all <;> omega

private def test (o : Ordering) (rev : Bool) : IR.Cmp → Bool
  | .eq => o == .eq
  | .lt => o == if rev then .gt else .lt
  | .le => o != if rev then .lt else .gt

private theorem ordered (n size : UInt64) (flip : Bool) (op : IR.Cmp) :
    (if flip then op.eval size n else op.eval n size) = test (position n.toNat size.toNat) flip op := by
  by_cases h : n.toNat < size.toNat <;> by_cases z : n.toNat = size.toNat
  all_goals simp only [position,h,z,↓reduceIte]
  all_goals cases flip <;> cases op <;> apply Bool.eq_iff_iff.mpr <;>
    simp [test,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,←UInt64.toNat_inj] <;> omega

structure Label where
  order : Ordering
  ok : Bool
  deriving DecidableEq

def all : List Label := [⟨.lt,false⟩,⟨.lt,true⟩,⟨.eq,false⟩,⟨.eq,true⟩,⟨.gt,false⟩,⟨.gt,true⟩]
theorem covers (l : Label) : l ∈ all := by rcases l with ⟨_ | _ | _, _ | _⟩ <;> decide

variable {I W V : Type} [DecidableEq W] [DecidableEq V] {e : World I W V}

def observe (r : Reader e p) (src : V) (n : Number W) (len : W) (o : Ordering)
    (backing : ∀ x, ∃ cap xs, (e x).object src = .buffer cap xs ∧ (e x).scalar len = xs.size.toUInt64)
    (order : ∀ x, position ((e x).number n).toNat ((e x).scalar len).toNat = o) : Reader e p :=
  {r with
    compare op a b := do
      if h : a=n ∧ b=.ref len then
        return ⟨test o false op,fun x => by
          rw [h.1,h.2,←order x]
          exact ordered ((e x).number n) ((e x).scalar len) false op⟩
      if h : a=.ref len ∧ b=n then
        return ⟨test o true op,fun x => by
          rw [h.1,h.2,←order x]
          exact ordered ((e x).number n) ((e x).scalar len) true op⟩
      r.compare op a b
    primitive op f m := match op with
      | .len d i =>
        if h : f.object? i = some src then
          some ⟨true,f.set! d (.word (.ref len)),m,fun x => by
            obtain ⟨cap,xs,v,size⟩ := backing x
            have held := (e x).held h
            rw [v] at held
            dsimp only
            rw [Env.put]
            simp only [runOp,readLength,held,bind,Except.bind,pure,Except.pure,Env.value,Env.number,size]⟩
        else none
      | other => r.primitive other f m}

end Vive.Core.Reference.Library.Collection.Dense.Preflight
