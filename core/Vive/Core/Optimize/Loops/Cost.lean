-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Work

namespace Vive.Core.Loops

/-- How a schedule processes a nonempty partial group. -/
inductive TailWork where
  | original
  | fixed (work : Work)
  | perLap (work : Work)
  deriving Inhabited, Repr

/-- Physical work affected by one alternative. The scalar tail runs the
    original operations by default. Recovery is paid only for groups that actually replay. -/
structure Cost where
  scalar : Work
  grouped : Work := {}
  entry : Work := {}
  recovery : Work := {}
  lanes : Nat := 1
  trips : Option Nat := none
  addedInstructions : Int := 0
  /-- Work shared across the original group, such as distinct cache-line transfers. -/
  scalarGroup : Work := {}
  /-- Dispatch already paid when testing the trip guard. -/
  dispatch : Work := {}
  expandedInstructions : Nat := 0
  constantBytes : Nat := 0
  tailWork : TailWork := .original
  deriving Inhabited, Repr

structure Quote where
  groupSaving : Int
  breakEven : Option Nat
  score : Int
  setup : Nat
  recovery : Nat
  growthBytes : Int
  observedWork : Option (Nat × Nat) := none
  deriving Inhabited, Repr

end Vive.Core.Loops
