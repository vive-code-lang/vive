-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Writes
import ViveProofs.Renderer.Peeling.Transfer

/-! A completed assignment to an unsigned word stores its canonical
    value. It can establish a local operand needed at a later
    declaration, even if the old cell had indeterminate contents. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {w : Worker} {s : Store} {f : Fragment}

private theorem tagged (typed : Peeling.Declared w s) (slot : (w.vars[i]?).map Variable.ty = some .u64) :
    Writes.Kind s i := by
  rw [Writes.Kind,typed]
  simpa only [Peeling.kinds,Worker.storage,Option.map_map,Function.comp_def] using slot

theorem assigned_value (store : Peeling.Declared w s) (slot : (w.vars[w.address p]?).map Variable.ty = some .u64)
    (ran : (Fragment.mk decls [.assign (.outer p) e] next).exec w.address s ops = some out) :
    ∃ val, e.eval ((State.enter decls s).lookup w.address) ops = some val ∧
      out.store (w.address p) = some (cell (Vive.Core.intWord val.val)) := by
  obtain ⟨val,eval_,after_⟩ := Option.bind_eq_some.mp ran
  obtain ⟨_,wrote,done⟩ := Option.bind_eq_some.mp after_
  cases done
  have kind : Writes.Kind (State.enter decls s).store (w.address p) := tagged store slot
  rcases Writes.assigned kind wrote with ⟨_,hit⟩ | ⟨no,_⟩
  · exact ⟨val,eval_,hit⟩
  · exact (no rfl).elim

private theorem through (xs : List Action) (st : State)
    (ran : executeWith ops a xs (fun cur => some ⟨last,cur.store⟩) st = some out)
    (ready : Writes.Eligible a i out.label xs st.store) : Writes.Known out.store i := by
  induction xs generalizing st with
  | nil => cases ran; exact ready.2.resolve_right (by simp [writesBefore])
  | cons op xs ih =>
    cases op with
    | initializeConst =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp rest
      exact ih _ done (Writes.stays ready rfl).later
    | assign =>
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ran
      obtain ⟨_,put_,done⟩ := Option.bind_eq_some.mp rest
      exact ih _ done (Writes.transit ready (Writes.updated ready.1 put_)).later
    | branch =>
      obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp ran
      have pending := Writes.stays ready rfl
      split at next
      · cases next; exact pending.exit rfl
      · exact ih _ next pending.later
    | overflow =>
      obtain ⟨_,_,first⟩ := Option.bind_eq_some.mp ran
      obtain ⟨_,_,second⟩ := Option.bind_eq_some.mp first
      obtain ⟨_,put_,third⟩ := Option.bind_eq_some.mp second
      obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp third
      have pending := Writes.transit ready (Writes.updated ready.1 put_)
      split at next
      · cases next; exact pending.exit rfl
      · exact ih _ next pending.later

theorem produced (store : Peeling.Declared w s) (put_ : produces w (.transfer f) out.label x)
    (ran : f.exec w.address s ops = some out) : Set w.address out.store x := by
  obtain ⟨must,kind⟩ := Bool.and_eq_true_iff.mp put_
  exact through f.body _ ran ⟨tagged store (beq_iff_eq.mp kind),.inr must⟩

end ViveProofs.Renderer.Motion
