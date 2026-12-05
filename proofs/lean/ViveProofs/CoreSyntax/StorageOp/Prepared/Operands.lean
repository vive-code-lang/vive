-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.Place
import ViveProofs.CoreSyntax.StorageOp.Prepared.Fields
import Vive.Core.Check.Elaboration

/-! Place operands select a declared field or receive a private
    borrowed or copied slot before their instruction. -/
namespace ViveProofs.CoreSyntax.StorageOp.Prepared
open Vive.Core Check
open Result (bind_ok)

private theorem fieldActual (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.fieldActual rs d line b n formal byValue = .ok (out,k)) :
    Frame out := by
  simp only [PlaceOperands.fieldActual,pure_bind] at ok
  repeat' first
    | cases Except.ok.inj ok; exact start
    | cases Except.ok.inj ok; apply Inventory.push start; right; reserved_word "field"
    | obtain ⟨⟨_,_⟩,added,done⟩ := bind_ok ok; cases Except.ok.inj done; exact path env start added
    | split at ok
    | obtain ⟨_,_,ok⟩ := bind_ok ok
    | contradiction

theorem actual (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.actual rs d line b n formal byValue = .ok (out,k)) :
    Frame out := by
  simp only [PlaceOperands.actual,pure_bind] at ok
  repeat' first
    | exact fieldActual env start ok
    | cases Except.ok.inj ok; apply Inventory.push start; right; reserved_word "borrow"
    | split at ok

private theorem bindNames {cmd : String} {args : List (String × Nat)} {state : PlaceOperands.Builder × List String}
    (env : FieldsNamed rs) (start : Frame state.1) (ok : args.foldlM (init := state) (fun (b,ns) (n,i) => do
      let (next,name) ← PlaceOperands.actual rs d line b n none ((cmd == "set" || cmd == "dup") && i == 1)
      return (next,name :: ns)) = .ok out) :
    Frame out.1 := by
  induction args generalizing state with
  | nil => cases Except.ok.inj ok; exact start
  | cons n fs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨next,_⟩,done,rest⟩ := bind_ok ok
    obtain ⟨⟨worker,idx⟩,added,done⟩ := bind_ok done
    cases Except.ok.inj done
    exact ih (actual env start added) rest

set_option maxHeartbeats 800000 in
private theorem resolvePlaces (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.resolvePlaces rs d line b = .ok (out,k)) :
    Frame out := by
  unfold PlaceOperands.resolvePlaces at ok
  repeat' first
    | (cases Except.ok.inj ok
       first
       | exact start
       | exact path env start work
       | exact bindNames env start work)
    | obtain ⟨_,work,ok⟩ := Result.bind_ok ok
    | simp only [pure_bind] at ok
    | split at ok
    | contradiction

theorem operation (env : FieldsNamed rs) (start : Frame b) (ok : PlaceOperands.operation rs d line b = .ok (out,k)) :
    Frame out := by
  obtain ⟨_,_,placed,opened⟩ := PlaceOperands.operation_cases ok
  have prior := resolvePlaces env start placed
  cases opened
  · exact prior
  · apply Inventory.push prior; right; reserved_word "element"

end ViveProofs.CoreSyntax.StorageOp.Prepared
