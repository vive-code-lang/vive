-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Arrays
import Vive.C.Service.Body.Objects.Cleanup

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

def Executes (e : Env) (fn : Release) := ∀ w p, Through (fill e) (fn w p) (fn (fill e w) p)

private theorem dispose_handle : Through (first e) (dispose w x) (dispose (fill e w) x) := by
  unfold dispose
  apply Through.static
  intro _
  apply Through.returns
  rfl

theorem owner : Executes e (Finalizer.owner ts) := by
  intro w p
  unfold Finalizer.owner
  apply Through.static
  intro _
  apply Through.bind load_to
  intro v
  apply Through.static
  intro h
  apply Through.bind dispose_handle
  rintro ⟨w,h⟩
  apply Through.static
  intro v
  exact store_to

private theorem data_at : Through id (Finalizer.dataAt ts w p ty i) (Finalizer.dataAt ts (fill e w) p ty i) :=
  Through.bind field fun _ => Through.refl

theorem descending (n : Nat) (ok : ∀ w i, Through (fill e) (fn w i) (fn (fill e w) i)) :
    Through (fill e) (Finalizer.descending fn start n w) (Finalizer.descending fn start n (fill e w)) := by
  induction n generalizing w with
  | zero => exact Through.returns rfl
  | succ n ih => exact Through.bind (ok _ _) fun _ => ih

private theorem count : Through id ((fieldValue ts w p key) >>= Storage.Value.asNat)
    ((fieldValue ts (fill e w) p key) >>= Storage.Value.asNat) := Through.bind field fun _ => Through.refl

local macro "transfer_visit" fn:term : tactic => `(tactic|
  repeat' first
    | with_reducible apply $fn
    | with_reducible apply Through.failed
    | with_reducible apply Through.returns <;> rfl
    | with_reducible apply descending
    | with_reducible apply Through.static
    | with_reducible apply Through.bind count
    | with_reducible apply Through.bind field
    | with_reducible apply Through.bind store_to
    | with_reducible apply Through.bind load_to
    | with_reducible apply Through.bind data_at
    | with_reducible intro x
    | simp only [id]
    | split)

theorem visit (how : Storage.Visit) (call : Executes e op) : Executes e (Finalizer.visit ts how op) := by
  intro w p
  unfold Executes at call
  cases how <;> simp only [Finalizer.visit,bind_pure,pure_bind]
  all_goals transfer_visit call <;> apply Through.returns <;> rfl

theorem invoke (n : Nat) (sym : String) : Executes e (Finalizer.invoke cat n sym) := by
  induction n generalizing sym
  all_goals
    intro w p
    by_cases h : sym = "vv_owner_drop"
    · subst sym; exact owner _ _
    by_cases h' : sym = "vv_buffer_free"
    · subst sym; exact dispose_to
    by_cases h'' : sym = "vv_slots_free"
    · subst sym; exact dispose_to
    simp only [Finalizer.invoke,h,h',h'']
  · exact Through.failed
  · apply Through.static
    intro d
    apply Through.static
    intro _
    apply Through.foldl
    intro w op
    apply visit
    apply_assumption

theorem release_to : Executes e (release cat sym) := invoke _ _

end Vive.C.Objects.Managed.Symbolic
