-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Window
import Vive.IEEE.Ambient.Reduction.Translation
import Vive.IEEE.Ambient.Formula.Program

/-!
# Read-only strided region preflight

The formal inputs supply scalar values and lengths indexed by
their occurrences in the actual argument lists. Constant range
checks run before the last-iteration walk. Each stream remembers
which declared temporary holds the byte offset for its own extent
test. The shape function returns a Boolean without accessing any
element or invoking numerical operations.
-/

namespace Vive.C.Views.Region

open IEEE

inductive Integer where
  | literal (v : UInt64)
  | port (i : Nat)
  deriving Repr, DecidableEq

def Integer.eval (values : Nat → UInt64) : Integer → UInt64
  | .literal n => n
  | .port i => values i

inductive Kind where
  | length
  | data
  | word
  | scalar (p : Precision)
  | output (p : Precision)
  deriving Repr, DecidableEq

abbrev Params := List (Kind × Nat)

structure Stream where
  offset : Nat
  length : Nat
  test : Window
  shift : Option IEEE.Ambient.Reduction.Translation
  deriving Repr, DecidableEq

structure Shape where
  name : String
  params : Params
  tests : List (Integer × UInt64)
  rank : Nat
  start : Integer
  stop : Nat
  streams : List Stream
  deriving Repr, DecidableEq

def Window.translated (w : Window) (t : Option IEEE.Ambient.Reduction.Translation)
    (values : Nat → UInt64) (start limit length : UInt64) :=
  if start < limit then w.allows (limit-start-1) (IEEE.Ambient.Reduction.track t values (limit-1)) length else true

def Shape.ready (s : Shape) (values sizes : Nat → UInt64) : Bool :=
  s.tests.all (fun (input,bound) => input.eval values ≤ bound) &&
  s.streams.all (fun b => b.test.translated b.shift values (s.start.eval values) (values s.stop) (sizes b.length))

end Vive.C.Views.Region
