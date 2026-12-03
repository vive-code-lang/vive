-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Adapter

/-!
# Physical parameter storage for an ambient leaf

A caller supplies a word or an unsigned floating carrier at each
argument index. The model reads each declared input and executes the
parsed operation. Refusal leaves the store intact. Success writes
the value through the final parameter after checking that the
corresponding object has the declared width and is writable.
-/

namespace Vive.C.Floating.Ambient

open IEEE.Ambient
open Scalar (Store Cell)

def fetch (s : Store) (p : Port) (i : Nat) : Option UInt64 := do
  let cell ← s i
  guard (cell.ty = storage p)
  let n ← cell.contents
  guard (0 ≤ n ∧ n.toNat < 2^p.width)
  return UInt64.ofNat n.toNat

def capture (s : Store) : Nat → List Port → Option (List UInt64)
  | _, [] => some []
  | i, p::ps => do
    return (← fetch s p i) :: (← capture s (i+1) ps)

def object (p : Port) (x : UInt64) : Cell := ⟨storage p, some x.toNat, true⟩

def updated (s : Store) (p : Port) (i : Nat) : Option UInt64 → Store
  | none => s
  | some x => Scalar.put s i (object p x)

def publish (s : Store) (p : Port) (i : Nat) : Option UInt64 → Option Store
  | none => some s
  | some x => do
    let cell ← s i
    guard (cell.writable && cell.ty == storage p && x.toNat < 2^p.width)
    return Scalar.put s i (object p x)

def Adapter.Run (a : Adapter) (env : Environment σ) (s : Store) (before : σ)
    (ok : Bool) (next : Store) (after : σ) :=
  ∃ xs out, capture s 0 a.operation.inputs = some xs ∧ a.Exec env xs before out after ∧
    out.isSome = ok ∧ publish s a.operation.output a.operation.inputs.length out = some next

end Vive.C.Floating.Ambient
