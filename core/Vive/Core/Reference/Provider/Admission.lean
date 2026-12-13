-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Foreign

namespace Vive.Core.Foreign

def Retained (d : Proc) (s : Slot) : Prop :=
  s.live = true ∧ d.liveOnExit true s = true ∧ d.liveOnExit false s = true

theorem Retained.onExit (h : Retained d s) (ok : Bool) : d.liveOnExit ok s = true := by
  cases ok <;> first | exact h.2.1 | exact h.2.2

theorem scoped_view (admitted : checkedParam d s records = .ok shape)
    (loan : s.ty.isByteView = true ∨ (s.ty matches .ref _ | .slice _) = true) :
    d.foreignMode.borrowsBytes = true ∧ Retained d s := by
  unfold checkedParam at admitted
  rcases loan with bytes|object
  · simp only [bytes,if_true] at admitted
    by_cases mode : d.foreignMode.borrowsBytes = true
    · refine ⟨mode,?_⟩
      by_cases held : (s.live && d.liveOnExit true s && d.liveOnExit false s) = true
      · simpa [Retained,and_assoc] using held
      · simp [mode,held,throw,bind,Except.bind,pure,Except.pure] at admitted
    · simp [mode,throw,bind,Except.bind,pure,Except.pure] at admitted
  · cases ty : s.ty <;> simp [ty] at object
    all_goals
      simp [ty, Ty.isByteView, Ty.byteCarrier, param, bind, Except.bind, pure, Except.pure, throw] at admitted
      by_cases mode : d.foreignMode.borrowsBytes = true
      · refine ⟨mode,?_⟩
        by_cases held : (s.live && d.liveOnExit true s && d.liveOnExit false s) = true
        · simpa [Retained,and_assoc] using held
        · simp only [Bool.and_eq_true] at held
          simp [mode,held] at admitted
          repeat' first | contradiction | split at admitted
      · simp [mode] at admitted <;> split at admitted <;> contradiction

theorem writable_view_admission (d : Proc) (s : Slot) (ty : s.ty.byteCarrier = .mutbytes) :
    checkedParam d s = .ok .writeBytes ↔
      d.foreignMode.borrowsBytes = true ∧ s.live = true ∧
      d.liveOnExit true s = true ∧ d.liveOnExit false s = true := by
  have byte : s.ty.isByteView := by
    cases h : s.ty <;> simp [h,Ty.byteCarrier] at ty <;> rfl
  cases m : d.foreignMode <;> cases l : s.live <;> cases y : d.liveOnExit true s <;>
    cases n : d.liveOnExit false s <;>
    simp [checkedParam, editsInput, ForeignMode.borrowsBytes, param, Param.objectType?, byte, ty, m, l, y, n] <;>
    first | rfl | exact fun impossible => nomatch impossible

/-- A direct writable view lends live elements. It cannot be a fresh
    result and neither ordinary exit consumes its descriptor. -/
theorem direct_view (direct : d.nativeLeaf = some (.external symbol))
    (typed : s.ty = .view true elem) :
    checkedParam d s records = .ok (.objectView elem) ↔
      editsInput d s = true ∧ d.foreignMode.borrowsBytes = true ∧
      Retained d s ∧ ObjectShape.allBitsValid records elem = .ok true := by
  have alive : editsInput d s = true → s.live = true := fun h =>
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  cases live : s.live <;>
    simp [checkedParam,typed,direct,Ty.isByteView,Ty.byteCarrier,param,methodParam,live,Retained,
      bind,Except.bind,pure,Except.pure,throw,Param.objectType?] at *
  · simp [alive]
  · repeat' split <;> simp_all

theorem transfers (checked : checkShape d records = .ok ()) (formal : s ∈ d.args) :
    transfersOnSuccess d s = true := by
  obtain ⟨_,_,transfer⟩ := Result.bind_ok checked
  unfold checkTransfers at transfer
  split at transfer
  · exact List.all_eq_true.mp (by assumption) s formal
  · contradiction

/-- A successful callback check ties the receiver to the driver's first
    argument and forbids transferring its context on either edge. -/
theorem callback_context (checked : checkCallback d target types records = .ok ()) :
    ∃ receiver context,
      target.args[0]? = some receiver ∧ d.args[0]? = some context ∧
      context.ty = receiver.ty.subst (target.params.zip types) ∧
      d.acceptsReceiver context.ty = true ∧
      Retained d context ∧ Retained target receiver := by
  have length : (target.params.length == types.length) = true := by
    by_cases h : (target.params.length == types.length) = true
    · exact h
    · simp [checkCallback,checkCallbackArity,h,throw,bind,Except.bind] at checked
  have caps : target.capabilities.used = false := by
    cases h : target.capabilities.used
    · rfl
    · simp [checkCallback,checkCallbackArity,length,h,throw,bind,Except.bind,pure,Except.pure] at checked
  simp only [checkCallback,checkCallbackArity,length,caps,Bool.false_eq_true,if_true,if_false,bind,Except.bind,pure,Except.pure,throw] at checked
  cases driver : d.args with
  | nil => simp [driver] at checked
  | cons ctx _ =>
    cases callback : target.args with
    | nil => simp [driver,callback] at checked
    | cons self _ =>
      simp only [driver,callback,List.head?_cons,List.map_cons] at checked
      have same : (ctx.ty == self.ty.subst (target.params.zip types)) = true := by
        by_cases h : (ctx.ty == self.ty.subst (target.params.zip types)) = true
        · exact h
        · simp [h] at checked
      have kind : d.acceptsReceiver ctx.ty = true := by
        by_cases h : d.acceptsReceiver ctx.ty = true
        · exact h
        · simp [h] at checked
      have held : Retained d ctx ∧ Retained target self := by
        by_cases h : Retained d ctx ∧ Retained target self
        · exact h
        · simp only [Retained,Proc.liveOnExit] at h
          simp only [same,Proc.liveOnExit,Bool.and_eq_true,and_assoc,h,if_false] at checked
          repeat' first | contradiction | split at checked
      exact ⟨self,ctx,by simp,by simp,beq_iff_eq.mp same,kind,held⟩

end Vive.Core.Foreign
