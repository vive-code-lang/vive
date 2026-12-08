-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Walk.Kernel

/-! The public caller may handle a typed error by writing 201 at the
    first position of the original parent, then reading its full length.
    A raw scalar trap propagates without entering this handler. -/
namespace Vive.Core.Reference.Library.Bytes.Walk.Public

def errorCode : Path → Option UInt64
  | .bounds | .width => some 7
  | .stopped => some 19
  | _ => none

theorem typedError (r : Request) (code : UInt64) : errorCode r.reason = some code ↔ r.result = some (.error code) := by
  unfold Request.result
  cases r.reason <;> simp [errorCode,Request.answer]

def handling (r : Request) := (errorCode r.reason).isSome && (r.flow.val == 1)
def reused (r : Request) := handling r && decide (r.view.length > 0)
def scaled (r : Request) := r.view.length * 100
def recovered (r : Request) := scaled r + ((errorCode r.reason).getD 0).toNat

def result (r : Request) : Option (Except UInt64 UInt64) :=
  if handling r then (if r.view.length > 0 then some (.ok (recovered r).toUInt64) else some (.error 7))
  else r.result

def updated (r : Request) := write r.final r.view 0 201
def final (r : Request) := if reused r then updated r else r.final
def contents (r : Request) (i : Nat) := if reused r && i == 0 then 201 else r.contents r.written i

theorem edited (r : Request) : Edited r.view r.mem (final r) (contents r) := by
  by_cases reuse : reused r
  · have inside : 0 < r.view.length := of_decide_eq_true (Bool.and_eq_true_iff.mp reuse).2
    simp only [final,reuse,↓reduceIte,updated]
    exact (r.edited.write r.valid inside 201 r.external).agrees (by simp [contents,reuse])
  · rw [final,if_neg reuse]
    exact r.edited.agrees (by simp [contents,reuse])

theorem recovers (r : Request) (error : r.result = some (.error code)) (mode : r.flow.val = 1)
    (room : 0 < r.view.length) :
    result r = some (.ok (r.view.length*100+code.toNat).toUInt64) ∧ final r = write r.final r.view 0 201 := by
  simp [result,handling,(typedError r code).mpr error,mode,room,final,reused,recovered,scaled,updated]

theorem trap (r : Request) (bad : r.result = none) : result r = none ∧ final r = r.final := by
  have no : errorCode r.reason = none := by
    cases h : errorCode r.reason
    · rfl
    · rw [(typedError ..).mp h] at bad; contradiction
  simp [result,handling,no,final,reused,bad]

def call (r : Request) : Adapter.Call :=
  ⟨r.args,r.mem,r.policy,r.completed,(result r).isSome,r.slots (result r),final r⟩

abbrev Certificate (p : Checked) (q : CheckedProc) := Adapter.Implementation call p q

theorem Certificate.exec (proof : Certificate p q) (r : Request) (enough : proof.cost.bound r.completed ≤ fuel) :
    Returns p r.policy fuel (Machine.frame q r.args) r.mem (result r).isSome (r.slots (result r)) (final r) ∧
      Edited r.view r.mem (final r) (contents r) :=
  ⟨(proof.executes r).extend enough,edited r⟩

end Vive.Core.Reference.Library.Bytes.Walk.Public
