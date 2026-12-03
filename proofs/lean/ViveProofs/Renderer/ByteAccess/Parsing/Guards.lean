-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Transfer

/-! The parsed guard uses the same descriptor, index and value
    as the assignment following its conditional jump. -/
namespace ViveProofs.Renderer.ByteAccess.Parsing
open Vive.C
open Scalar (Expr Place Tokens)
open Views.Transfer

/-- The guard reads the length field of exactly the descriptor from
    the data access and compares it to the transfer's index. -/
inductive Extent (op : Operands) : Expr → Bounds → Prop where
  | checked : Extent op (.binary .lt op.index (.load (.outer (.field op.view "len")))) .checked
  | conditional (flag : String) : Extent op
      (.orElse (.load (.outer (.name flag))) (.binary .lt op.index (.load (.outer (.field op.view "len")))))
      (.preflight flag)

theorem extent_iff : extent op guard_ = some mode ↔ Extent op guard_ mode := by
  constructor
  · intro h
    unfold extent at h
    split at h
    · rename_i eq
      subst guard_
      cases Option.some.inj h
      exact .checked
    split at h
    · split at h
      · rename_i eq
        subst_vars
        cases Option.some.inj h
        exact .conditional _
      · contradiction
    · contradiction
  · intro h
    cases h <;> simp [extent,Operands.room]

def small (word : Expr) : Expr := .binary .le word (.literal .int 255)

private theorem fits {op : Operands} : op.fits = some test ↔ ∃ val, op.action = .store val ∧ test = small val := by
  unfold Operands.fits
  cases op.action <;> simp [small,eq_comm]

inductive Conditions (op : Operands) : Option Expr → Checks → Prop where
  | absent : Conditions op none ⟨.omitted,false⟩
  | room (ok : Extent op test bound) : Conditions op (some test) ⟨bound,false⟩
  | width (store : op.action = .store value) : Conditions op (some (small value)) ⟨.omitted,true⟩
  | both (ok : Extent op test bound) (store : op.action = .store value) :
      Conditions op (some (.andAlso test (small value))) ⟨bound,true⟩

private theorem different (h : Extent op guard_ b) : op.fits ≠ some guard_ := by
  intro eq
  obtain ⟨val,_,bad⟩ := fits.mp eq
  cases h <;> simp [small] at bad

theorem conditions_iff : conditions op guard_ = some tested ↔ Conditions op guard_ tested := by
  constructor
  · intro h
    unfold conditions at h
    split at h
    · cases Option.some.inj h
      exact .absent
    · split at h
      · rename_i width
        obtain ⟨value,store,rfl⟩ := fits.mp width
        obtain ⟨mode,valid,rfl⟩ := Option.map_eq_some.mp h
        exact .both (extent_iff.mp valid) store
      · contradiction
    · split at h
      · rename_i width
        obtain ⟨value,store,rfl⟩ := fits.mp width
        cases Option.some.inj h
        exact .width store
      · obtain ⟨mode,valid,rfl⟩ := Option.map_eq_some.mp h
        exact .room (extent_iff.mp valid)
  · intro h
    cases h with
    | absent => rfl
    | room h =>
      have neq := different h
      have ok := extent_iff.mpr h
      cases h <;> simp [conditions,neq,ok]
    | width store => simp [conditions,Operands.fits,store,small]
    | both bound store => simp [conditions,extent_iff.mpr bound,Operands.fits,store,small]

end ViveProofs.Renderer.ByteAccess.Parsing
