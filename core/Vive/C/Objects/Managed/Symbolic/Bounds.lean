-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Cells
import Vive.C.Storage.Word
import Vive.C.Storage.Execution

namespace Vive.C.Objects.Managed.Symbolic
open Storage (Value)
open Scalar (Number Binary CType)

def Above (k : Nat) (e : Env) : Prop := ∀ i,k ≤ (e i).toNat

/-- Determine a comparison on the entire interval [k, 2^64).
    When an endpoint lies inside the interval, the result must be
    independent of equality at that endpoint. -/
def high (k : Nat) (op : Binary) (y : Int) : Option Bool :=
  match op with
  | .lt => if y ≤ k then some false else none
  | .ge => if y ≤ k then some true else none
  | .le | .eq => if y < k then some false else none
  | .gt | .ne => if y < k then some true else none
  | _ => none

def turn : Binary → Binary
  | .lt => .gt | .ge => .le | .le => .ge | .gt => .lt
  | op => op

def limit (k : Nat) (backward : Bool) (op : Binary) (c : Number) : Option Bool := do
  let ty := if backward then c.ty.common .u64 else CType.u64.common c.ty
  guard (ty == .u64)
  high k (if backward then turn op else op) (CType.u64.convert c.val)

theorem wordNumber (x : UInt64) : CType.u64.convert x.toNat = x.toNat := by
  exact congrArg Number.val (Storage.Word.converted x)

private theorem forward {x : UInt64} (cmp : high k op (CType.u64.convert c.val) = some b)
    (wide : CType.u64.common c.ty = .u64) (h : k ≤ x.toNat) :
    Scalar.binary op (Storage.Word.number x) c = some (Scalar.truth b) := by
  cases op <;> simp [high] at cmp
  all_goals rcases cmp with ⟨cmp,rfl⟩
  all_goals simp only [Scalar.binary,wide,wordNumber]
  all_goals congr 2; simp; omega

private theorem reverse {x : UInt64} (cmp : high k (turn op) (CType.u64.convert c.val) = some b)
    (wide : c.ty.common .u64 = .u64) (h : k ≤ x.toNat) :
    Scalar.binary op c (Storage.Word.number x) = some (Scalar.truth b) := by
  cases op <;> simp [turn,high] at cmp
  all_goals rcases cmp with ⟨cmp,rfl⟩
  all_goals simp only [Scalar.binary,wide,wordNumber]
  all_goals congr 2; simp; omega

theorem left {x : UInt64} (hit : limit k false op c = some b) (h : k ≤ x.toNat) :
    Storage.binary ts op (.word x) (.number c) = some (.bool b) := by
  simp [limit,guard] at hit
  split at hit <;> try contradiction
  rename_i wide
  have eq := forward hit wide h
  simp [Storage.binary,Storage.Value.word,Storage.Value.bool,eq]

theorem right {x : UInt64} (hit : limit k true op c = some b) (h : k ≤ x.toNat) :
    Storage.binary ts op (.number c) (.word x) = some (.bool b) := by
  simp [limit,guard] at hit
  split at hit <;> try contradiction
  rename_i wide
  have eq := reverse hit wide h
  simp [Storage.binary,Storage.Value.word,Storage.Value.bool,eq]

end Vive.C.Objects.Managed.Symbolic
