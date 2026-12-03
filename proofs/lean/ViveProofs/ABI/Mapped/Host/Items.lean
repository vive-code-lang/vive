-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Binding

/-! Compose nested host bindings. Each value can refer to the byte
regions appended for its own subtree. A later sibling extends the
region table and preserves the earlier subtree's representation. -/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Reference
open ViveProofs.HostEntry (Binding Items)

def Located (m : Memory) (start : Nat) (rs : Array ByteArray) :=
  ∀ {i x}, rs[i]? = some x → m.regions[start+i]? = some x

namespace Located
variable {a b : Array ByteArray} {m : Memory}

theorem left (h : Located m start (a ++ b)) : Located m start a := by
  intro i x hit
  exact h ((Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hit).1).trans hit)

theorem right (h : Located m start (a ++ b)) : Located m (start+a.size) b := by
  intro i x hit
  rw [Nat.add_assoc]
  apply h
  rw [Array.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  exact hit

theorem appended (a b : Array ByteArray) : Located {regions := a ++ b} a.size b := by
  have both : Located {regions := a ++ b} 0 (a ++ b) := by intro i x eq; simpa
  have part : Located {regions := a ++ b} (0+a.size) b := right both
  rwa [Nat.zero_add] at part

end Located

def Provides (rs : List Record) (ty : Ty) (x : HostInput) (P : Memory → Value → Prop) :=
  ∀ start, ∃ v extra, Binding rs ty x start v extra ∧ ∀ m, Located m start extra → P m v

theorem Provides.map (binds : Provides rs ty x P) (f : ∀ m v, P m v → Q m v) : Provides rs ty x Q := by
  intro start
  obtain ⟨v,added,head,h⟩ := binds start
  exact ⟨v,added,head,fun m match_ => f m v (h m match_)⟩

theorem gather {xs : List (Ty × HostInput)} {P : Nat → Memory → Value → Prop}
    (ready : ∀ i pair, xs[i]? = some pair → Provides rs pair.1 pair.2 (P i)) (start : Nat) :
    ∃ ys extra, Items rs xs start ys extra ∧ ys.length = xs.length ∧
      ∀ m, Located m start extra → ∀ i, i < xs.length → ∃ v, ys[i]? = some v ∧ P i m v := by
  induction xs generalizing P start with
  | nil => exact ⟨[],#[],.nil,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,one,head,first⟩ := ready 0 x rfl start
    obtain ⟨vs,other,rest,size,tail⟩ := ih (P := fun i => P (i+1)) (fun i pair hit => ready (i+1) pair hit) (start+one.size)
    refine ⟨v::vs,one++other,.cons head rest,by simp [size],?_⟩
    intro m located i bound
    cases i with
    | zero => exact ⟨_,rfl,first m (Located.left located)⟩
    | succ i => exact tail m (Located.right located) i (by simpa using bound)

end ViveProofs.ABI.Mapped.Host
