-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Ambient.Formula.Adapter
import Vive.C.Floating.Ambient.Storage
import Vive.IEEE.Ambient.Formula.Meaning

/-!
# Physical execution of a native formula adapter

Read the typed input objects, perform the guard checks, then evaluate
the formulas and stage their ordered return values. Publication
writes successive distinct result objects of the declared carrier
types. The refusal path returns before any publication.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE.Ambient IEEE.Ambient.Formula
open Scalar (Store)

def Function.Exec (f : Function) (host : Host σ) (xs : List UInt64) (before : σ)
    (out : Option (List UInt64)) (after : σ) :=
  Supplied f.program.inputs xs ∧ perform host f.program (f.prepare xs) before out after

def writeAll (s : Store) (i : Nat) : List Port → List UInt64 → Option Store
  | [], [] => some s
  | p::ps,v::vs => do
    let next ← Ambient.publish s p i (some v)
    writeAll next (i+1) ps vs
  | _,_ => none

def publishAll (s : Store) (p : IEEE.Ambient.Formula.Program) : Option (List UInt64) → Option Store
  | none => some s
  | some xs => writeAll s p.inputs.length p.outputs xs

def Function.Run (f : Function) (host : Host σ) (s : Store) (before : σ) (ok : Bool) (next : Store) (after : σ) :=
  ∃ xs out, capture s 0 f.program.inputs = some xs ∧ f.Exec host xs before out after ∧
    out.isSome = ok ∧ publishAll s f.program out = some next

end Vive.C.Floating.Ambient.Formula
