-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Cost

namespace Vive.Core.Loops

/-- Compare like units (1024ths of an issued operation per scalar iteration).
    For an unknown trip report the marginal saving and its break-even guard.
    An exact trip amortizes setup and charges the selected tail. -/
def Cost.quote (c : Cost) (p : Prices := {}) : Quote := Id.run do
  let width := max 1 c.lanes
  let entry := c.entry.units p
  let scalar := c.scalar.units p
  let saving := (width * scalar + c.scalarGroup.units p : Int) - c.grouped.units p
  let setup := entry + c.dispatch.units p
  let gain := saving.toNat
  let breakEven := if gain == 0 then none else some <| match c.tailWork with
    | .original => width * (setup / gain + 1)
    | .fixed tail =>
      -- Bound the tail cost and any loss of shared group credit.
      let lost := c.scalarGroup.units p - c.grouped.units p
      width * (setup + tail.units p + lost) / gain + 1
    | .perLap step =>
      let lap := step.units p
      if lap < scalar then
        -- Full groups pay down setup. Individual laps can cover its
        -- remainder before the next group is complete.
        width * (setup / gain) + min width (setup % gain / (scalar - lap) + 1)
      else
        width * ((setup + (width - 1) * (lap - scalar)) / gain + 1)
  let score := match c.trips with
    | some 0 => 0
    | some n =>
      let r := n % width
      let tail : Int := match c.tailWork with
        | .original => 0
        | .fixed work => if r == 0 then 0 else (r * scalar : Int) - work.units p
        | .perLap step => (r : Int) * ((scalar : Int) - step.units p)
      ((n / width : Nat) * saving + tail - setup) * 1024 / (n : Int)
    | none => saving * 1024 / (width : Int)
  return ⟨saving,breakEven,score,entry + c.dispatch.units p,c.recovery.units p,c.addedInstructions*p.instructionBytes + c.constantBytes,none⟩

/-- Charge scalar work on the paths that actually ran. Common tail work
    cancels in the score. A failed group pays its speculation and actual
    scalar replay. The entry predicate is charged on both outcomes. -/
def Cost.quoteHistory (c : Cost) (p : Prices) (h : History) : Quote := Id.run do
  let q := c.quote p
  let width := max 1 c.lanes
  let unit := c.scalar.units p
  let scalar := (width * unit + c.scalarGroup.units p) * h.committedGroups +
    (h.scalarSteps + h.replaySteps) * unit
  let replay := if q.recovery == 0 then h.replaySteps * unit else
    (h.replaySteps * q.recovery + width - 1) / width
  let planned := h.entries * c.dispatch.units p + h.attempts * c.entry.units p +
    (h.committedGroups + h.rejectedGroups) * c.grouped.units p + replay + h.scalarSteps * unit
  let steps := max 1 (h.committedGroups * width + h.scalarSteps + h.replaySteps)
  return {q with
    score := ((scalar : Int) - planned) * 1024 / (steps : Int)
    observedWork := some (scalar,planned)}

end Vive.Core.Loops
