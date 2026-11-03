-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.WordCircuit

namespace Vive.Std.Compression

open Vive.Core.WordCircuit

/-- The chain and the sixteen-word rolling schedule share one observable context. -/
structure Layout where
  chainWords : Nat
  scheduleOffset : Nat

def Layout.wordCount (layout : Layout) := layout.scheduleOffset + 16

def Layout.byteCount (layout : Layout) := (4 * layout.wordCount).toUInt64

def Layout.scheduleBytes (layout : Layout) : UInt64 × UInt64 :=
  ((4 * layout.scheduleOffset).toUInt64, layout.byteCount)

/-- Run a SHA compression circuit and write back the chain and circular schedule.
    Words between the chain and schedule retain their input values. -/
def Layout.build (layout : Layout) (memory : Array Word) (rounds : Nat)
    (expand : Array Word → Nat → Build Word)
    (round : Nat → Array Word → Word → Build (Array Word)) : Build (Array Word) := do
  let mut state := memory.extract 0 layout.chainWords
  let mut ring := memory.extract layout.scheduleOffset layout.wordCount
  for i in [:rounds] do
    let j := i % 16
    if i ≥ 16 then ring := ring.set! j (← expand ring i)
    state ← round i state ring[j]!
  let mut out := memory
  for i in [:layout.chainWords] do out := out.set! i (← truncate (← binary .add state[i]! memory[i]!))
  for i in [:16] do out := out.set! (layout.scheduleOffset+i) ring[i]!
  return out

end Vive.Std.Compression
