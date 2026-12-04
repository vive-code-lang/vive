-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Half.Flags
import ViveProofs.Arithmetic.Ambient.Environment
import ViveProofs.Arithmetic.Ambient.Half

/-!
# Calling-thread semantics of binary16 conversions

Strict evaluation uses the current rounding mode. Driver evaluation
can select a fixed rounding mode or follow the current mode. The
target specifies whether narrowing treats a binary32 subnormal as
signed zero when DAZ is active. These casts preserve subnormal half
outputs and subnormal half inputs under either setting of FTZ.

A cast can return precisely when its raised conditions do not
intersect the enabled traps. On return it merges those conditions
into the existing sticky flags and preserves all control fields.
-/

namespace ViveProofs.Arithmetic.Ambient.Half

open Vive.IEEE.Ambient (Supplied)
open Vive.IEEE.Ambient.Half (Cast Convert Backend)

structure Target where
  detect : Tininess := .after
  driverMode : Option Mode := none
  honorsDAZ : Bool := false
  deriving Repr

def mode (t : Target) (st : State) (op : Cast) :=
  match op.policy with
  | .strict => st.mode
  | .driver => t.driverMode.getD st.mode

def operand (t : Target) (st : State) : (op : Cast) → BitVec op.src → BitVec op.src
  | .widen _, x => x
  | .narrow _, x => if t.honorsDAZ && st.subnormals.zeroInput then zeroSubnormal .binary32 x else x

variable (t : Target) (st : State) (op : Cast) (x : BitVec op.src)

def conditions := raised (mode t st op) t.detect op (operand t st op x)
def expected := answer (mode t st op) op (operand t st op x)
def acceptsResult := Answer (mode t st op) op (operand t st op x)
def allows := (conditions t st op x).Disjoint st.enabled
def step := {st with sticky := st.sticky.merge (conditions t st op x)}

theorem retained (flag : Flag) :
    (step t st op x).sticky.raised flag ↔ st.sticky.raised flag ∨ (conditions t st op x).raised flag :=
  Flags.merge_iff ..

theorem possible : acceptsResult t st op x (expected t st op x) := answer_valid ..

def convert (target : Target) : Convert State := fun cast input old output next =>
  allows target old cast input ∧ acceptsResult target old cast input output ∧ next = step target old cast input

def service (target : Target) (enabled : Bool) : Backend State := if enabled then some (convert target) else none

def input (cast : Cast) (xs : List UInt64) := BitVec.ofNat cast.src (xs.headD 0).toNat

def eligible (op : Cast) (enabled : Bool) (xs : List UInt64) := enabled && op.accepts (xs.headD 0)

variable {op x}

theorem convert_iff : (∃ y u, convert t op x st y u) ↔ allows t st op x :=
  ⟨fun ⟨_,_,valid,_,_⟩ => valid,fun ok => ⟨_,_,ok,possible t st ..,rfl⟩⟩

theorem exec_iff (enable : Bool) (ready : Supplied op.inputs xs) :
    op.Exec (service t enable) xs st ys after ↔
      if eligible op enable xs then
        ∃ y, convert t op (input op xs) st y after ∧ ys = some [y.toNat.toUInt64]
      else ys = none ∧ after = st := by
  simp only [Cast.Exec,ready,true_and,eligible,service,Cast.effect]
  cases enable <;> simp only [Bool.false_eq_true,Bool.false_and,Bool.true_and,↓reduceIte] <;> rfl

theorem progress (enable : Bool) (ready : Supplied op.inputs xs) :
    (∃ ys after, op.Exec (service t enable) xs st ys after) ↔ (eligible op enable xs → allows t st op (input op xs)) := by
  simp only [exec_iff t st enable ready]
  by_cases ok : eligible op enable xs
  · simp only [ok,↓reduceIte,true_implies]
    constructor
    · rintro ⟨_,_,_,h,_⟩
      exact h.1
    · intro allowed
      obtain ⟨v,u,h⟩ := (convert_iff t st).mpr allowed
      exact ⟨_,u,v,h,rfl⟩
  · simp [ok]

theorem masked (enable : Bool) (ready : Supplied op.inputs xs) (masks : st.enabled = {}) :
    ∃ ys after, op.Exec (service t enable) xs st ys after :=
  (progress t st enable ready).mpr fun _ => by simp only [allows,masks,Flags.disjoint_empty]

theorem controls (run : op.Exec (service t enable) xs st ys after) :
    after.mode = st.mode ∧ after.subnormals = st.subnormals ∧ after.enabled = st.enabled ∧
      ∀ flag, st.sticky.raised flag → after.sticky.raised flag := by
  have h := (exec_iff t st _ run.1).mp run
  split at h
  · obtain ⟨_,⟨_,_,rfl⟩,_⟩ := h
    exact ⟨rfl,rfl,rfl,fun f has => (retained ..).mpr (Or.inl has)⟩
  · rw [h.2]
    exact ⟨rfl,rfl,rfl,fun _ h => h⟩

end ViveProofs.Arithmetic.Ambient.Half
