-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Slots

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

abbrev Comparison (k : Nat) (cmp : IR.Cmp) (a b : Number) :=
  {v : Bool // ∀ e, Above k e → cmp.eval (num e a) (num e b) = v}

private def bounds (rev : Bool) : IR.Cmp → C.Scalar.Binary
  | .eq => .eq
  | .lt => if rev then .gt else .lt
  | .le => if rev then .ge else .le

private theorem compare (b a : UInt64) (hi : k ≤ a.toNat) (rev : Bool) (cmp : IR.Cmp)
    (h : C.Objects.Managed.Symbolic.high k (bounds rev cmp) b.toNat = some v) :
    (if rev then cmp.eval b a else cmp.eval a b) = v := by
  cases rev <;> cases cmp <;> simp [C.Objects.Managed.Symbolic.high,bounds] at h
  all_goals obtain ⟨bound,rfl⟩ := h
  all_goals simp [IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  all_goals first | omega | (intro h; cases h; omega)

def comparison (k : Nat) (cmp : IR.Cmp) : (a b : Number) → Option (Comparison k cmp a b)
  | .lit a,.lit b => some ⟨cmp.eval a b,fun _ _ => rfl⟩
  | .ref i,.lit b =>
    match h : C.Objects.Managed.Symbolic.high k (bounds false cmp) b.toNat with
    | some r => some ⟨r,fun e hi => compare b (e i) (hi i) false cmp h⟩
    | none => none
  | .lit b,.ref i =>
    match h : C.Objects.Managed.Symbolic.high k (bounds true cmp) b.toNat with
    | some r => some ⟨r,fun e hi => compare b (e i) (hi i) true cmp h⟩
    | none => none
  | .ref i,.ref j =>
    if h : i = j then
      some ⟨cmp.eval 0 0,fun _ _ => by rw [h]; cases cmp <;> simp [IR.Cmp.eval]⟩
    else none

def scalar? (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) : (op : Op) → Option (Effect cut cfg s m op)
  | .set dst a => do
    let ⟨x,args⟩ ← number s a
    return ⟨true,s.set! dst (.word x),m,fun e _ => by simp only [runOp,args e,set,bind,Except.bind]; rfl⟩
  | .bin f dst a b => do
    let ⟨x,h⟩ ← fixed s a
    let ⟨y,g⟩ ← fixed s b
    return ⟨true,write s dst (.word (f.eval x y)),m,fun e _ => by
      simp only [runOp,h e,g e,written,bind,Except.bind]; rfl⟩
  | .cmp f a b => do
    let ⟨x,h⟩ ← number s a
    let ⟨y,g⟩ ← number s b
    let ⟨ok,cmp⟩ ← comparison cut f x y
    return ⟨ok,s,m,fun e hi => by simp only [runOp,h e,g e,cmp e hi,bind,Except.bind]; rfl⟩
  | .clear dst => some ⟨true,clear s dst,m,fun _ _ => by rw [runOp,cleared]; rfl⟩
  | .move src dst => do
    let ⟨v,h⟩ ← live s src
    return ⟨true,write (clear s src) dst v,m,fun e _ => by simp only [runOp,h e,written,cleared,bind,Except.bind]; rfl⟩
  | .drop i => do
    let ⟨v,h⟩ ← live s i
    return ⟨true,clear s i,release v m,fun e _ => by simp only [runOp,h e,cleared,bind,Except.bind]; rfl⟩
  | .len dst i => do
    let ⟨n,h⟩ ← length s i
    return ⟨true,write s dst (.word n.toUInt64),m,fun e _ => by simp only [runOp,h e,written,bind,Except.bind]; rfl⟩
  | _ => none

end Vive.Core.Native.ObjectC.Managed.Symbolic
