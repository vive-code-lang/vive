-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-!
A sample index may be translated by an input word before it is multiplied by an element width. The translation uses the language's modular word arithmetic.
-/

namespace Vive.IEEE.Ambient.Reduction

structure Translation where
  origin : Nat
  dest : Nat
  minus : Bool
  deriving Repr, DecidableEq

def Translation.eval (t : Translation) (values : Nat → UInt64) (i : UInt64) :=
  if t.minus then i - values t.origin else values t.origin + i

def track (t : Option Translation) (values : Nat → UInt64) (i : UInt64) := t.elim i (·.eval values i)

def position (t : Option Translation) (values : Nat → UInt64) (i : Nat) :=
  t.elim i (fun v => (v.eval values i.toUInt64).toNat)

end Vive.IEEE.Ambient.Reduction
