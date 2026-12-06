-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Values
import Vive.Core.Reference.Typing.Loans.Actuals

/-! Constrained scalar arguments transfer without byte-window narrowing. A return uses the last actual position, including repeated registers. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env} {d : Proc} {i j : Nat} {dst : Slot} {xs : List Nat}

private theorem nonwindow (h : relevant rs ty) : ty.isWindow = false := by
  cases ty <;> first | rfl | contradiction

private theorem actual (app : Application g d [] xs ws) (arg : xs[j]? = some i)
    (formal : d.args[j]? = some dst) (kind : relevant g.records dst.ty ∨ relevant g.records (g.ty i)) : g.ty i = dst.ty := by
  have rel := (Typed.actual_type app arg formal).1
  simp only [List.zip_nil_right, Disposal.subst_empty] at rel
  rcases rel with eq | shared
  · exact eq
  rcases Ty.sharedView_cases shared with ⟨_ | _,a,b⟩ | ⟨_,a,b⟩ <;> simp [Ty.bytesOf,a,b,relevant,refined,structured,FrameOccupancy.Composition.layout] at kind

private theorem inside {s : Slots} (width : s.size = g.slots.size) (read : s[i]! = some v) : i < g.slots.size := by
  rw [←width]
  by_cases bound : i < s.size
  · exact bound
  rw [getElem!_neg s i bound] at read
  contradiction

theorem Values.arguments (valid : Values g.records g.slots s) (width : s.size = g.slots.size) (app : Application g d [] xs ws)
    (prep : prepareCall s xs ws = .ok (some (args,views))) : Values g.records d.args.toArray args := by
  intro j dst formal v hit
  rw [List.getElem?_toArray] at formal
  by_cases kind : relevant g.records dst.ty
  · have bound := app.2.1.symm ▸ (List.getElem?_eq_some_iff.mp formal).1
    have arg := getElem?_pos xs j bound
    have same := actual app arg formal (.inl kind)
    rw [(Typed.Loans.unwindowed (out:=s) app arg formal (nonwindow kind) prep).1] at hit
    rw [←same] at kind ⊢
    exact valid.get (inside width hit) hit
  exact Valid.plain (Bool.eq_false_iff.mpr kind)

theorem Values.resume (valid : Values g.records g.slots s) (width : s.size = g.slots.size)
    (callee : g.callee name = some d) (app : Application g d [] xs ws)
    (prep : prepareCall s xs ws = .ok (some (args,views))) (returned : Values g.records d.args.toArray values) :
    Values g.records g.slots (restoreArgs (moveArgs s xs) xs (restoreParents views values)) := by
  intro i src found v held
  by_cases kind : relevant g.records src.ty
  case neg => exact Valid.plain (Bool.eq_false_iff.mpr kind)
  by_cases passed : i ∈ xs
  · have same : g.ty i = src.ty := by simp [Env.ty,Env.slot,found]
    have bound : i < (Typing.entry g).size := by simpa [Typing.entry] using (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨_,dst,arg,formal,_,eq⟩ := Typed.Loans.call_position (ts:=[]) (ws:=ws) (ok:=true)
      (values:=restoreParents views values) callee app.2.1 passed bound (by simpa [Typing.entry] using width)
    have ty := same.symm.trans (actual app arg formal (.inr (same.symm ▸ kind)))
    rw [ty] at kind ⊢
    rw [eq,(Typed.Loans.unwindowed app arg formal (nonwindow kind) prep).2] at held
    exact returned _ _ (by simpa using formal) _ held
  rw [CallInventory.value_eq_join,Range.call_other _ _ _ _ passed,←CallInventory.value_eq_join] at held
  exact valid _ _ found _ held

end ViveProofs.Execution.Domains
