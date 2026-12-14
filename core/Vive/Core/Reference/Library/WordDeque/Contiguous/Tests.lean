-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Contiguous.Slots

/-! Use the placement path to discharge the worker’s branch
    conditions and bounded arithmetic on its interval endpoints. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Contiguous
open Image.Blocks

open Adapter
def last (s : Route) := s = .endPack ∨ s = .startPack
def dense (s : Route) := s = .full ∨ last s
def next (s : Route) := s = .back ∨ dense s
instance (s : Route) : Decidable (last s) := inferInstanceAs (Decidable (_ ∨ _))
instance (s : Route) : Decidable (dense s) := inferInstanceAs (Decidable (_ ∨ _))
instance (s : Route) : Decidable (next s) := inferInstanceAs (Decidable (_ ∨ _))

private theorem oneRun (x : Input α s) : (ring x).len ≤ (ring x).high ↔ s = .keep := by
  rw [←Nat.not_lt]
  change ¬(ring x).wraps ↔ _
  constructor
  · intro h; exact Classical.byContradiction fun e => h (wrappedPath x e).wraps
  · intro e; subst s; exact path x
private theorem first (x : Input α s) (ok : s ≠ .keep) : (ring x).high ≤ free (ring x) ↔ s = .front := by
  have h := path x
  cases s
  · contradiction
  · simp [h.2]
  · simp [h.2.1]
  all_goals simp [h.2.1.high]
private theorem second (x : Input α s) (ok : next s) : (ring x).low ≤ free (ring x) ↔ s = .back := by
  have h := path x
  rcases ok with rfl | rfl | rfl | rfl
  · simp [h.2.2]
  all_goals simp [h.2.1.low]
private theorem zero (x : Input α s) (ok : dense s) : free (ring x) = 0 ↔ s = .full := by
  have h := path x
  rcases ok with rfl | rfl | rfl
  · simp [h.2.2]
  all_goals simp [h.2.2.1]
private theorem smaller (x : Input α s) (ok : last s) : (ring x).low < (ring x).high ↔ s = .endPack := by
  have h := path x
  rcases ok with rfl | rfl <;> simp [h.2.2.2]
private def lt (s : Route) (a b : Mark) (cond : Prop) [Decidable cond]
    (h : ∀ x : Input α s, loc x a < loc x b ↔ cond) : Comparison (env (α:=α) (s:=s)) .lt (.ref a) (.ref b) :=
  ⟨decide cond,fun x => by
    change IR.Cmp.lt.eval (loc x a).toUInt64 (loc x b).toUInt64 = _
    rw [cmp_lt (bounded x a) (bounded x b)]
    simp only [h x]⟩
private def le (s : Route) (a b : Mark) (cond : Prop) [Decidable cond]
    (h : ∀ x : Input α s, loc x a ≤ loc x b ↔ cond) : Comparison (env (α:=α) (s:=s)) .le (.ref a) (.ref b) :=
  ⟨decide cond,fun x => by
    change IR.Cmp.le.eval (loc x a).toUInt64 (loc x b).toUInt64 = _
    rw [cmp_le (bounded x a) (bounded x b)]
    simp only [h x]⟩
def compare (s : Route) (op : IR.Cmp) (a b : Number Mark) :
    Option (Comparison (env (α:=α) (s:=s)) op a b) := match op,a,b with
  | .le,.ref .len,.ref .high => some (le s .len .high _ oneRun)
  | .le,.ref .high,.ref .free =>
    if h : s ≠ .keep then some (le s .high .free _ (fun x => first x h)) else none
  | .le,.ref .low,.ref .free =>
    if h : next s then some (le s .low .free _ (fun x => second x h)) else none
  | .eq,.ref .free,.lit n =>
    if h : dense s ∧ n=0 then
      some ⟨decide (s = .full),fun x => by
        obtain ⟨ok,rfl⟩ := h
        change IR.Cmp.eq.eval (loc x .free).toUInt64 0 = _
        rw [isZero (bounded x .free)]; simp only [loc,zero x ok]⟩ else none
  | .lt,.ref .low,.ref .high =>
    if h : last s then some (lt s .low .high _ (fun x => smaller x h)) else none
  | _,_,_ => none

private theorem width (x : Input α s) (h : s ≠ .keep) :
    (ring x).low.toUInt64+(ring x).high.toUInt64 = (ring x).len.toUInt64 := by
  rw [←UInt64.ofNat_add,Nat.add_comm,(wrappedPath x h).width]
private theorem interval (x : Input α s) (k : Mark) :
    (env x).number (key (position s)) + (env x).scalar k = (dest (ring x) s+loc x k).toUInt64 := by
  rw [address,place]; exact (UInt64.ofNat_add ..).symm

def calculate (s : Route) (op : IR.Bin) (a b : Number Mark) :
    Option (Calculation (env (α:=α) (s:=s)) op a b) := match op,a,b with
  | .sub,.ref .cap,.ref .head => some ⟨.ref .high,fun x => word_sub x.val.valid.head_le⟩
  | .sub,.ref .cap,.ref .len => some ⟨.ref .free,fun x => word_sub x.val.valid.bound⟩
  | .sub,.ref .len,.ref .high =>
    if h : s ≠ .keep then some ⟨.ref .low,fun x => word_sub (Nat.le_of_lt (wrappedPath x h).wraps)⟩ else none
  | .add,.ref .low,.ref .high => if h : s ≠ .keep then some ⟨.ref .len,fun x => width x h⟩ else none
  | .add,a,.ref .low =>
    if h : a = key (position s) then some ⟨.ref .cut,fun x => by subst a; exact interval x .low⟩ else none
  | .add,a,.ref .len =>
    if h : a = key (position s) then some ⟨.ref .stop,fun x => by subst a; exact interval x .len⟩ else none
  | _,_,_ => none

end Contiguous

end Vive.Core.Reference.Library.WordDeque
