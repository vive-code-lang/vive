-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Model
import Vive.IEEE

/-!
# Executing a uniquely determined IEEE operation

The portable integer routines compute the canonical bits of a strict
floating primitive. A calculation whose result is a NaN can depend
on the platform's choice of payload. The exact reader accepts only
a determined result for every primitive it executes.
-/
namespace Vive.C.Floating
open Vive.IEEE

namespace ExactPlatform

def canonical {method : Type} : (p : Precision) → Invocation p method → Raw p
  | p, .ofInt n => pack p (decide (n < 0)) n.natAbs 1 0
  | p, .convert src x => convert src p x
  | p, .sqrt _ x => sqrt p x
  | p, .binary op x y => op.apply p x y
  | p, .fma x y z => fma p x y z

def determined (p : Precision) (request : Invocation p) :=
  !(IEEE.decode p (canonical p request)).isNaN

end ExactPlatform

def Formula.determined (get : Scalar.Lookup) : Formula → Bool
  | .integer _ => true
  | .bits p c => (c.request get p).any (ExactPlatform.determined p)

def Fragment.exact (f : Fragment) (addr : Scalar.Address) (store : Scalar.Store) : Option Scalar.Exit := do
  let get := (Scalar.State.enter [] store).lookup addr
  if let some next ← redirect get f.branch then return ⟨next,store⟩
  guard (f.rhs.determined get)
  f.exec ExactPlatform.canonical addr store

end Vive.C.Floating
