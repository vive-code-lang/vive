-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State

/-! Saved word stacks depend on the visible operand and its physical bank.
Unrelated private copies can differ while saving and restoring. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (Context Rows keys)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d k : Nat} {x : Arg} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : Scheduler.World}

theorem save (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (site₂ : b.proc.code[pc]? = some (.step (.bank (.save k x)) y n))
    (ok : k < a.proc.decl.slots.length) (visible : Visibility.argument (positions p a.proc b.proc pc).visible x)
    (next : (positions p a.proc b.proc pc).covered (positions p a.proc b.proc y)) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  rw [←live.width] at ok
  have same := Banks.keys_size live.banks
  have size : s.size = ls.size := live.past.width.trans live.width.symm
  unfold Moves
  rw [Banks.save_tick site₁ ok size,Banks.save_tick site₂ (same ▸ ok) (live.agree.size.symm.trans (size.trans same)),live.agree.word visible]
  cases (readArg t x).toOption with
  | none => exact .error
  | some v =>
    refine .next path ⟨live.past.scheduled site₁ .save,live.here.next site₂ (.head _),live.agree.widen next,?_,?_⟩
    · simpa using live.width
    · rw [Banks.saved_keys,Banks.saved_keys,live.banks]

theorem restore (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (site₁ : a.proc.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (site₂ : b.proc.code[pc]? = some (.step (.bank (.restore d k)) y n))
    (ok : k < a.proc.decl.slots.length) (put : d < a.proc.decl.slots.length)
    (next : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  rw [←live.width] at ok put
  have same := Banks.keys_size live.banks
  have valid : k < (keys ls).length := by simpa using ok
  let id := (keys ls)[k]
  have found : (keys ls)[k]? = some id := List.getElem?_eq_getElem valid
  unfold Moves
  rw [Banks.pop_tick site₁ found put,Banks.pop_tick site₂ (live.banks ▸ found) (same ▸ put)]
  cases id.saved with
  | nil =>
    exact .next path (live.keep (live.past.scheduled site₁ .missing) (live.here.taken site₂ rfl false)
      (live.agree.widen next.2) Banks.pop_keys Banks.pop_keys)
  | cons v _ =>
    refine .next path ⟨live.past.scheduled site₁ .restored,live.here.taken site₂ rfl true,
      (installed live.agree).widen next.1,?_,?_⟩
    · simpa using live.width
    · rw [Banks.restored_keys,Banks.restored_keys,live.banks]

end Vive.Compiler.Optimization.Scheduled
