-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Scan.Trace

/-! The sign of an admitted comparison is determined by the first
    unequal unsigned byte pair. The same array can supply both
    pointers with different offsets. -/
namespace ViveProofs.Renderer.Views.Scan
open Vive C.Views C.Views.Scan
open C.Views.Counted (operand constant bump)

variable {j : Job} {m : Heap} {i : UInt64} {n : Nat} {r : Ordering}

def offset (start : UInt64) (n : Nat) := start+n.toUInt64

@[simp] theorem initial (i : UInt64) : offset i 0 = i := by simp [offset]

private theorem shifted (i : UInt64) (n : Nat) : offset i (n+1) = offset (i+1) n := by
  apply UInt64.toNat_inj.mp
  simp only [offset,UInt64.toNat_add,UInt64.toNat_ofNat',show (1:UInt64).toNat = 1 by rfl]
  omega

def Prefix (j : Job) (m : Heap) (from_ : UInt64) (n : Nat) :=
  ∀ k < n, ∃ x, j.pair m (offset from_ k) = some (x,x)

def Sign (j : Job) (m : Heap) (from_ : UInt64) (n : Nat) (result_ : Ordering) :=
  (result_ = .eq ∧ Prefix j m from_ n) ∨ ∃ k < n, Prefix j m from_ k ∧
    ∃ a b, j.pair m (offset from_ k) = some (a,b) ∧ a ≠ b ∧ result_ = C.Views.Scan.order a b

private theorem none_ : Prefix j m i 0 := by intro k hk; omega

private theorem cons (head : j.pair m i = some (x,x)) (tail : Prefix j m (i+1) n) : Prefix j m i (n+1) := by
  intro k hk
  cases k
  · exact ⟨x,by rw [initial,head]⟩
  · rw [shifted]; apply tail; omega

theorem classification (ran : j.prefix m i n = some r) : Sign j m i n r := by
  induction n generalizing i with
  | zero =>
    exact .inl ⟨(Option.some.inj ran).symm,none_⟩
  | succ n ih =>
    obtain ⟨⟨a,b⟩,pair,more⟩ := Option.bind_eq_some.mp ran
    change (if a = b then j.prefix m (i+1) n else some (C.Views.Scan.order a b)) = some r at more
    split at more
    · rename_i same
      subst b
      rcases ih more with ⟨eq,all_⟩ | ⟨k,hk,pre,a,b,diff,neq,sign⟩
      · exact .inl ⟨eq,cons pair all_⟩
      · exact .inr ⟨k+1,by omega,cons pair pre,a,b,by rw [shifted,diff],neq,sign⟩
    · rename_i neq
      exact .inr ⟨0,by omega,none_,a,b,by rw [initial,pair],neq,(Option.some.inj more).symm⟩

theorem regular (valid : ∀ k < n, (j.pair m (offset i k)).isSome) : ∃ r, j.prefix m i n = some r := by
  induction n generalizing i with
  | zero => exact ⟨.eq,rfl⟩
  | succ n ih =>
    obtain ⟨⟨a,b⟩,hit⟩ := Option.isSome_iff_exists.mp (valid 0 (by omega))
    rw [initial] at hit
    rw [Job.prefix,hit]
    change ∃ r, (if a = b then j.prefix m (i+1) n else some (C.Views.Scan.order a b)) = some r
    split
    · apply ih
      intro k hk
      rw [← shifted]
      exact valid _ (by omega)
    · exact ⟨_,rfl⟩

theorem compared (fits : j.first ≤ j.stop)
    (valid : ∀ k < j.stop.toNat-j.first.toNat, (j.pair m (offset j.first k)).isSome) :
    let n := j.stop.toNat-j.first.toNat
    ∃ r, j.memcmp m = some r ∧ Sign j m j.first n r ∧ Cursor.run m (lap j*n+1) (.more j.begin) = some (.done r) := by
  obtain ⟨r,h⟩ := regular valid
  exact ⟨r,h,classification h,by rw [result fits,Job.memcmp,h]; rfl⟩

end ViveProofs.Renderer.Views.Scan
